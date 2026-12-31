/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.CountableGibbs
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.Pricing.FlatBaseMaxEntropy
import PricedGrammars.Sweep.Ramp.ClassDensityCoordinates
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The flat base: its relative entropy, and the penalised objective over every repeat measure

The flat law `ℙ_x` on the derivations from `s` is the derivation law of the flat rows
`sizeTiltRows unitCharge x` at a parameter `0 < x` below the radius of convergence `ρ` of the
counting series; it gives a derivation `τ` the mass `x^{|τ|}/C_s(x)`, `|τ|` its size (`nodeCount`)
and `C_s(x)` the counting series. Against this base the relative entropy of any law `Q` on the
derivations is an affine function of the entropy and the expected size of `Q`:
`KL(Q ‖ P_x) = −H(Q) + ln(1/x)·E_Q|τ| + ln C_s(x)`. So the penalised objective
`L_λ(Q) = KL(Q ‖ P_x) + λ·r(Q)` over a repeat measure `ℛ` (`RepeatMeasure`, `r(Q)`
its per-draw reading of a stage drawn from `Q` after a history) prices a node at `ln(1/x)` and a
unit of the reading at `λ`, less the entropy.

Replacing `Q` by the law uniform within every size with the size law of `Q` does not raise the
divergence, and, when the history is uniform within every size, does not raise the per-draw
reading: the stage part is `Σ_τ Φ_τ(Q(τ))` with each `Φ_τ(q) = ∫_0^q φ_τ` convex and, under such a
history, the same function on every derivation of one size, so Jensen within each (finite) size
class applies. With the fact that a minimiser over the class-size family also beats every member
of the family's closure, the untruncated projection minimises `L_λ` over all laws.

## Main results

The flat law and its relative entropy (a productive grammar preconditioned at `s`,
with `0 < x` below the radius of convergence of the counting series, `Skeleton.sizeWall` at the unit
charge):

* `Skeleton.flatLaw_singleton` — the point masses of the flat law are `x^{|τ|}/C_s(x)`.
* `Skeleton.flatLaw_pos_uniform` — the flat law charges every derivation and gives equal
  mass to derivations of one size.
* `Skeleton.flatLaw_discreteRelEntropy_eq` — the relative entropy to `ℙ_x` in `EReal`,
  for every probability law `Q`.

The penalised objective over every repeat measure:

* `Ramp.IsMinimizer.lagrangian_le_of_isClosureMember` — a minimiser over the family beats
  every member of its closure (probability base, history of probability laws, a stage of at
  least one draw), at every repeat measure.
* `RepeatMeasure.stagePartOf_le_of_classUniform`,
  `RepeatMeasure.perDraw_le_of_classUniform` — over a history whose mass profile
  is constant on every finite class, a law uniform within every class with the class masses of a
  law `Q` has no larger stage part and no larger per-draw reading than `Q` (both probability
  laws; history of probability laws for the per-draw reading).
* `Skeleton.rampFlatBase_objective_eq` — the relative entropy to `ℙ_x` and the
  objective `L_λ` over any repeat measure, in `EReal`, for every law `Q`.
* `Skeleton.rampFlatBase_sizeUniform_le` — the size-uniform law with the size law of
  `Q` exists; every such law is no farther from `ℙ_x` and, against a history of earlier stages
  each uniform within every size, has no larger per-draw reading, at every repeat measure.
* `Skeleton.rampFlatBase_untruncatedProjection_lagrangian_le` — against such a history
  on checkpoints with slack, the untruncated projection minimises `L_λ` over all laws on the
  derivations, at every strength and every repeat measure.

A base that is not uniform within some size:

* `Ramp.classUniform_of_forall_lagrangian_le` — a law that minimises the penalised objective over
  all laws, at a base charging every outcome and a history of probability laws, both uniform within
  every class, with finite classes and a stage of at least one draw, is uniform within every class.
* `Ramp.classUniform_of_isMember` — a member of the class-invariant family that is uniform within
  every class has a base that is.
* `Skeleton.exists_lagrangian_lt_truncatedProjection` — where the base gives different masses to two
  derivations of one size, the ramp does not minimise, at any strength, the penalised objective
  against a reference law that charges every derivation and is uniform within every size, on
  checkpoints with slack and over earlier stages uniform within every size.

## Modeling decisions

* **Every repeat measure at once.** The statements quantify over an arbitrary
  `RepeatMeasure`; only its interface is used: run consistency
  (`RepeatMeasure.total_extend`), the gradient read through the mass profile, and the convexity of
  one term of the stage part (`RepeatMeasure.integral_gradient_tangent`).
* **Laws on derivations** are probability measures on `G.Derivation s`; the entropy of `Q` is
  `CountableResidual.treeEntropy` of its point masses, the expected size the lower integral of
  `nodeCount` in `[0, ∞]`, the divergence `InformationTheory.discreteRelEntropy`.
* **`EReal` identities.** The identities are stated in `EReal` so that an infinite expected size
  is carried: then both sides are `⊤` (the entropy's real value enters with any value, being added
  to `⊤`). An infinite expected size forces `x < 1`, since at `x ≥ 1` a finite counting series
  makes the derivation set finite.
* **The flat law** is named by its rows at `x`; no law is edited. Every statement takes any
  measure `Pm` that is the derivation law of those rows. The size-uniform law with a given size
  law is named as a member of the closure of the class-size family of `ℙ_x`
  (`ClassInvariantLaw.exists_isClosureMember_classMasses`); a member of the family is drawn
  from a draw law (`Skeleton.stage_drawLaw_theory`), not by reweighting rows.
* **The history** is uniform within every size when each earlier stage's law gives equal mass to
  any two derivations of one size; then every derivation of one size has the same mass profile,
  which is all that is used.

## Scope

The affine reading of the divergence is specific to the flat base, whose point masses depend on a
derivation only through its size. At a base not uniform within some size the ramp minimises the
penalised objective against no reference law that charges every derivation and is uniform within
every size, for a history that is uniform within every size on checkpoints with slack
(`Skeleton.exists_lagrangian_lt_truncatedProjection`). The comparison of readings needs the history
to be uniform within every size (for the generic lemmas: a mass profile constant on every class, and
finite classes); without it the statement is not made. The minimisation over all laws needs, besides
that history, the checkpoints with slack (a stage of at least one draw). The equality cases are not
stated, and the finiteness of the entropy plays no role in the identities.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

relative entropy, flat law, Boltzmann law, repeat measure, maximum entropy, Jensen inequality,
penalised projection
-/

@[expose] public section
section FlatBaseRelEntropy

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap ClassInvariantLaw RepeatPenalty

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The point masses of the flat law** below the radius of convergence: `ℙ_x{τ} = x^{|τ|}/C_s(x)`,
for every law `Pm` that is the derivation law of the flat rows at `x`. Here `G` is productive and
preconditioned at `s`, and `x > 0`. -/
lemma flatLaw_singleton (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) {Pm : Measure (G.Derivation s)}
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      Pm = G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s) (τ : G.Derivation s) :
    Pm {τ} = ENNReal.ofReal x ^ nodeCount τ / sizeTransform G G.unitCharge x s := by
  obtain ⟨hPp, rfl⟩ := hPm
  have hs := sizeTransform_ne_top_of_lt_sizeWall hxw
  exact derivationMeasure_sizeTiltRows_unitCharge_singleton hG hx
    (sizeTransform_unitCharge_ne_top_of_start hG hpre hx hs) hPp
    (sizeTiltRows_unitCharge_safe hG hpre hx hs
      (sizeTiltExpectedSize_unitCharge_ne_top_of_lt_sizeWall hG hpre hx hxw s)).2.2.1 τ

/-- The flat law charges every derivation and gives equal mass to derivations of one size. Here `G`
is productive and preconditioned at `s`, and the flat law `Pm` is the size tilt at the unit charge
with `x > 0` below the size wall at `s`. -/
lemma flatLaw_pos_uniform (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) {Pm : Measure (G.Derivation s)}
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      Pm = G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s) :
    (∀ τ, Pm {τ} ≠ 0) ∧ ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' → Pm {τ} = Pm {τ'} :=
  ⟨fun τ => by
    rw [flatLaw_singleton hG hpre hx hxw hPm]
    exact ENNReal.div_ne_zero.2 ⟨pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne',
      sizeTransform_ne_top_of_lt_sizeWall hxw⟩,
   fun τ τ' h => by
    rw [flatLaw_singleton hG hpre hx hxw hPm, flatLaw_singleton hG hpre hx hxw hPm, h]⟩

/-- **The relative entropy to the flat law.** Below the radius of convergence, for every law `Q` on
the derivations from `s`: `KL(Q ‖ P_x) = −H(Q) + ln(1/x)·E_Q|τ| + ln C_s(x)` in `EReal`, where
`E_Q|τ|` is the expected size in `[0, ∞]`; at an infinite expected size both sides are `⊤`. Here `G`
is productive and preconditioned at `s`, and `x > 0`. -/
theorem flatLaw_discreteRelEntropy_eq (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) {Pm : Measure (G.Derivation s)}
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      Pm = G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (Q : Measure (G.Derivation s)) [IsProbabilityMeasure Q] :
    ((InformationTheory.discreteRelEntropy Q Pm : ℝ≥0∞) : EReal) =
      -(((CountableResidual.treeEntropy G (fun τ => Q {τ})).toReal : ℝ) : EReal) +
        ((Real.log (1 / x) : ℝ) : EReal) * ((∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q : ℝ≥0∞) : EReal) +
        ((Real.log (sizeTransform G G.unitCharge x s).toReal : ℝ) : EReal) := by
  set C := sizeTransform G G.unitCharge x s with hC
  have hCtop : C ≠ ⊤ := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hCpos : 0 < C.toReal := ENNReal.toReal_pos (sizeTransform_unitCharge_ne_zero hG hx s) hCtop
  set θ := Real.log (1 / x) with hθdef
  set Γ : G.Derivation s → ℝ := fun τ => (nodeCount τ : ℝ) with hΓ
  set q : G.Derivation s → ℝ := fun τ => (Q {τ}).toReal with hqdef
  have hq0 : ∀ τ, 0 ≤ q τ := fun _ => ENNReal.toReal_nonneg
  have hQq : ∀ τ, Q {τ} = ENNReal.ofReal (q τ) := fun τ =>
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hq1 : HasSum q 1 := hasSum_of_tsum_ofReal_eq hq0 zero_le_one (by
    rw [← tsum_congr hQq, InformationTheory.tsum_measure_singleton, measure_univ,
        ENNReal.ofReal_one])
  have hexp : ∀ y : ℝ, 0 < y → ∀ τ, Real.exp (-(Real.log (1 / y) * Γ τ)) = y ^ nodeCount τ := by
    intro y hy τ
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy, one_div, Real.log_inv, hΓ]
    ring_nf
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall G.unitCharge s →
      Summable fun τ => Real.exp (-(Real.log (1 / y) * Γ τ)) := by
    intro y hy hyw
    have h := ENNReal.summable_toReal (f := fun τ : G.Derivation s => ENNReal.ofReal y ^
      nodeCount τ) (by
        rw [← sizeTransform_unitCharge]; exact sizeTransform_ne_top_of_lt_sizeWall hyw)
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hy.le] at h
    simpa only [hexp y hy] using h
  have hZ := hsum x hx hxw
  have hZC : ∑' τ, Real.exp (-(θ * Γ τ)) = C.toReal := by
    rw [hC, toReal_sizeTransform_unitCharge hx.le s]
    exact tsum_congr (hexp x hx)
  have hKL : InformationTheory.discreteRelEntropy Q Pm = InformationTheory.discDiv (fun τ
      => ENNReal.ofReal (q τ))
      (fun τ => ENNReal.ofReal (Real.exp (-(θ * Γ τ)) / ∑' τ', Real.exp (-(θ * Γ τ')))) := by
    rw [InformationTheory.discreteRelEntropy_eq]
    congr 1
    · exact funext hQq
    · funext τ
      rw [flatLaw_singleton hG hpre hx hxw hPm τ, hZC, hexp x hx,
        ENNReal.ofReal_div_of_pos hCpos, ENNReal.ofReal_toReal hCtop, ENNReal.ofReal_pow hx.le]
  have hE : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q = ∑' τ, ENNReal.ofReal (q τ * Γ τ) := by
    rw [lintegral_countable']
    refine tsum_congr fun τ => ?_
    rw [hQq τ, ENNReal.ofReal_mul (hq0 τ), mul_comm, hΓ, ENNReal.ofReal_natCast]
  have hH : (CountableResidual.treeEntropy G (fun τ => Q {τ})).toReal =
      -∑' τ, q τ * Real.log (q τ) := by
    rw [CountableResidual.tsum_mul_log (by
      rw [ExpectedCounts.totalMass, InformationTheory.tsum_measure_singleton, measure_univ]),
          neg_neg]
  by_cases hfin : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q = ⊤
  · -- an infinite expected size: then `x < 1`, and both sides are `⊤`
    have hx1 : x < 1 := by
      by_contra hx1
      rw [not_lt] at hx1
      have hfinite : Finite (G.Derivation s) := by
        by_contra hinf
        rw [not_finite_iff_infinite] at hinf
        apply hCtop
        rw [hC, sizeTransform_unitCharge]
        refine top_le_iff.1 ?_
        calc (⊤ : ℝ≥0∞) = ∑' _τ : G.Derivation s, (1 : ℝ≥0∞) :=
              (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
          _ ≤ _ := ENNReal.tsum_le_tsum fun τ => one_le_pow₀ (ENNReal.one_le_ofReal.2 hx1)
      have := Fintype.ofFinite (G.Derivation s)
      rw [lintegral_countable', tsum_fintype] at hfin
      exact (ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (measure_ne_top _ _)) hfin
    obtain ⟨r, -, hxr, hrw⟩ := ENNReal.lt_iff_exists_real_btwn.1 hxw
    have hxr' : x < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hxr).1
    have hr : 0 < r := hx.trans hxr'
    have hθ : Real.log (1 / r) < θ :=
      Real.log_lt_log (one_div_pos.2 hr) (one_div_lt_one_div_of_lt hx hxr')
    have htop := InformationTheory.discDiv_exp_eq_top (Γ := Γ) (fun τ => Nat.cast_nonneg _) hθ
      (hsum r hr hrw) hq0 hq1 (by rw [← hE]; exact hfin)
    have hθpos : 0 < θ := Real.log_pos (one_lt_one_div hx hx1)
    rw [hKL, htop, hfin, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hθpos, ← EReal.coe_neg,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · -- a finite expected size `c`: the Gibbs identity
    set c := (∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q).toReal with hcdef
    have hc : HasSum (fun τ => q τ * Γ τ) c :=
      hasSum_of_tsum_ofReal_eq (fun τ => mul_nonneg (hq0 τ) (Nat.cast_nonneg _))
        ENNReal.toReal_nonneg (by rw [← hE, hcdef, ENNReal.ofReal_toReal hfin])
    have hdiv := InformationTheory.discDiv_exp_eq hZ hq0 hq1 hc
    have hle := Real.tsum_negMulLog_le_mul_add_log_tsum_exp hZ hq0 hq1 hc
    have hneg : ∑' τ, Real.negMulLog (q τ) = -∑' τ, q τ * Real.log (q τ) := by
      rw [← tsum_neg]
      exact tsum_congr fun τ => by rw [Real.negMulLog, neg_mul]
    have hy : 0 ≤ ∑' τ, q τ * Real.log (q τ) + θ * c +
        Real.log (∑' τ, Real.exp (-(θ * Γ τ))) := by linarith
    rw [hKL, hdiv, EReal.coe_ennreal_ofReal, max_eq_left hy, hH, ← EReal.coe_ennreal_toReal hfin,
      ← hcdef, hZC]
    rw [hZC] at hy
    norm_cast
    ring

end Skeleton

end PricedGrammars

end FlatBaseRelEntropy

section PenalisedObjective

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

/-- Under a family whose stage laws give equal mass to any two outcomes of one class, two
outcomes of one class have the same mass profile. -/
lemma massProfile_lawProfile_eq_of_classUniform {T : Type*} [MeasurableSpace T] {ι κ : Type*}
    (F : DrawFamily T κ) (cls : T → ι)
    (hF : ∀ k ∈ F.stages, ∀ τ τ' : T, cls τ = cls τ' → F.law k {τ} = F.law k {τ'})
    {τ τ' : T} (h : cls τ = cls τ') :
    massProfile F.lawProfile τ = massProfile F.lawProfile τ' := by
  simp only [massProfile, DrawFamily.lawProfile, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun k hk => by rw [hF k hk τ τ' h]

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

end Ramp

section

open Ramp
open ClassInvariantLaw Occupancy
variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

namespace RepeatMeasure

variable (R : RepeatMeasure T)

/-- **Uniformising within classes does not raise the stage part.** Over a profile of probability
laws whose mass profile is constant on every finite class, a probability law `Q'` uniform within
every class, with the class masses of a probability law `Q`, has a stage part at most that of `Q`
(Jensen for the convex `Φ(q) = ∫_0^q φ` within each class). -/
theorem stagePartOf_le_of_classUniform {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (m : ℕ) (cls : T → ι) (hfin : ∀ c, (cls ⁻¹' {c}).Finite)
    (hpc : ∀ τ τ' : T, cls τ = cls τ' → massProfile p τ = massProfile p τ')
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hQ' : ∀ τ τ' : T, cls τ = cls τ' → Q' {τ} = Q' {τ'})
    (hmass : ∀ c, Q' (cls ⁻¹' {c}) = Q (cls ⁻¹' {c})) :
    stagePartOf R.gradient p m Q' ≤ stagePartOf R.gradient p m Q := by
  set f : Measure T → T → ℝ := fun μ τ =>
    ∫ u in (0 : ℝ)..(μ {τ}).toReal, R.gradient (massProfile p τ) m u with hfdef
  have hf0 : ∀ (μ : Measure T) [IsProbabilityMeasure μ] (τ : T), 0 ≤ f μ τ := fun μ _ τ =>
    R.integral_gradient_nonneg (hp.isMassProfile τ) m ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one μ τ)
  have hE : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      ENNReal.ofReal (stagePartOf R.gradient p m μ) =
        ∑' c, ∑' b : ↥(cls ⁻¹' {c}), ENNReal.ofReal (f μ b) := fun μ _ => by
    rw [stagePartOf, ENNReal.ofReal_tsum_of_nonneg (hf0 μ) (R.summable_stagePartOf hp m μ),
      ← ENNReal.tsum_fiberwise _ cls]
  rw [← ENNReal.ofReal_le_ofReal_iff (R.stagePartOf_nonneg hp m Q), hE, hE]
  refine ENNReal.tsum_le_tsum fun c => ?_
  set S := (hfin c).toFinset with hSdef
  have hS : ∀ g : T → ℝ≥0∞, ∑' b : ↥(cls ⁻¹' {c}), g b = ∑ b ∈ S, g b := fun g => by
    have h := Finset.tsum_subtype' S g
    rwa [(hfin c).coe_toFinset] at h
  rw [hS (fun b => ENNReal.ofReal (f Q' b)), hS (fun b => ENNReal.ofReal (f Q b)),
    ← ENNReal.ofReal_sum_of_nonneg fun b _ => hf0 Q' b,
    ← ENNReal.ofReal_sum_of_nonneg fun b _ => hf0 Q b]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmem : ∀ b ∈ S, cls b = c := fun b hb => (hfin c).mem_toFinset.1 hb
  rcases S.eq_empty_or_nonempty with he | ⟨τ0, hτ0⟩
  · simp [he]
  have hc : ∀ b ∈ S, cls b = cls τ0 := fun b hb => by rw [hmem b hb, hmem τ0 hτ0]
  set g := R.gradient (massProfile p τ0) m with hg
  set q' := (Q' {τ0}).toReal with hq'
  have hgf : ∀ (μ : Measure T) (b : T), b ∈ S →
      f μ b = ∫ u in (0 : ℝ)..(μ {b}).toReal, g u := fun μ b hb => by
    change ∫ u in (0 : ℝ)..(μ {b}).toReal, R.gradient (massProfile p b) m u = _
    rw [hg, hpc b τ0 (hc b hb)]
  have hQS : ∀ (μ : Measure T) [IsFiniteMeasure μ],
      ∑ b ∈ S, (μ {b}).toReal = (μ (cls ⁻¹' {c})).toReal := fun μ _ => by
    rw [← ENNReal.toReal_sum fun b _ => measure_ne_top μ _, sum_measure_singleton,
      (hfin c).coe_toFinset]
  have hsumq : ∑ b ∈ S, (Q {b}).toReal = S.card * q' := by
    rw [hQS, ← hmass, ← hQS, Finset.sum_congr rfl fun b hb => by rw [hQ' b τ0 (hc b hb)],
      Finset.sum_const, nsmul_eq_mul]
  have hh := hp.isMassProfile τ0
  have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
  have hq'1 : q' ≤ 1 := toReal_measure_singleton_le_one Q' τ0
  have htan : ∀ b ∈ S, (∫ u in (0 : ℝ)..q', g u) + g q' * ((Q {b}).toReal - q') ≤
      ∫ u in (0 : ℝ)..(Q {b}).toReal, g u := fun b _ =>
    R.integral_gradient_tangent hh m hq'0 hq'1 ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q b)
  rw [Finset.sum_congr rfl fun b hb => (hgf Q' b hb).trans (by rw [hQ' b τ0 (hc b hb)]),
    Finset.sum_congr rfl fun b hb => hgf Q b hb]
  have hsum := Finset.sum_le_sum htan
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsumq] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, sub_self, mul_zero, add_zero] at hsum ⊢
  exact hsum

/-- **Uniformising within classes does not raise the per-draw reading.** Over a history of
probability laws, each giving equal mass to any two outcomes of one finite class, a probability law
uniform within every class, with the class masses of a probability law `Q`, has a per-draw reading
at most that of `Q`, at every draw count of the stage. -/
theorem perDraw_le_of_classUniform {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (cls : T → ι)
    (hfin : ∀ c, (cls ⁻¹' {c}).Finite)
    (hFc : ∀ k ∈ F.stages, ∀ τ τ' : T, cls τ = cls τ' → F.law k {τ} = F.law k {τ'})
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hQ' : ∀ τ τ' : T, cls τ = cls τ' → Q' {τ} = Q' {τ'})
    (hmass : ∀ c, Q' (cls ⁻¹' {c}) = Q (cls ⁻¹' {c})) (m : ℕ) :
    R.perDraw F Q' m ≤ R.perDraw F Q m := by
  rw [perDraw, perDraw, R.total_extend hF Q' m, R.total_extend hF Q m]
  gcongr
  exact R.stagePartOf_le_of_classUniform (isLawProfile_lawProfile hF) m cls hfin
    (fun τ τ' h => massProfile_lawProfile_eq_of_classUniform F cls hFc h) Q Q' hQ' hmass

end RepeatMeasure

end

namespace Ramp

open ClassInvariantLaw Occupancy
variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-- **A minimiser over the family minimises over its closure too**, at every repeat measure:
against a history of probability laws and a stage of at least one draw, a minimiser of the
penalised objective over the members of the family of a probability base does at least as well as
every member of the closure (a law with a class factor that may vanish on some classes). -/
theorem IsMinimizer.lagrangian_le_of_isClosureMember {P : Measure T} [IsProbabilityMeasure P]
    {cls : T → ι} {R : RepeatMeasure T} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    {Qm Q' : Measure T} (h : IsMinimizer P cls R F m lam Qm) (hQ' : IsClosureMember P cls Q') :
    lagrangian P R F m lam Qm ≤ lagrangian P R F m lam Q' := by
  have := hQ'.isProbabilityMeasure
  set K : ℝ≥0∞ := (lam : ℝ≥0∞) * R.perDraw F P m with hKdef
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top P hm)
  have hmix : ∀ a : ℝ≥0, 0 < a → a ≤ 1 →
      lagrangian P R F m lam Qm ≤ lagrangian P R F m lam Q' + a * K := by
    intro a ha0 ha1
    refine (h.2 _ (RepeatPenalty.isMember_mix_self hQ' ha0 ha1)).trans ?_
    rw [lagrangian_eq, lagrangian_eq]
    have h1 := RepeatPenalty.discreteRelEntropy_mix_le P Q' P ha1
    rw [InformationTheory.discreteRelEntropy_self, mul_zero, zero_add] at h1
    have h2 := R.perDraw_mix_le hF P Q' ha1 m
    have hb : ((1 - a : ℝ≥0) : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.2 tsub_le_self
    calc InformationTheory.discreteRelEntropy (a • P + (1 - a) • Q') P +
          (lam : ℝ≥0∞) * R.perDraw F (a • P + (1 - a) • Q') m
        ≤ ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.discreteRelEntropy Q' P + (lam : ℝ≥0∞) *
          ((a : ℝ≥0∞) * R.perDraw F P m + ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw F Q' m) := by
          gcongr
      _ = ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.discreteRelEntropy Q' P +
          ((1 - a : ℝ≥0) : ℝ≥0∞) * ((lam : ℝ≥0∞) * R.perDraw F Q' m) + a * K := by
          rw [hKdef]; ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_of_le_one_left zero_le hb)
          (mul_le_of_le_one_left zero_le hb)) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set M : ℝ≥0 := K.toNNReal + 1 with hM
  have hM0 : 0 < M := by positivity
  set a : ℝ≥0 := min 1 (ε / M) with ha
  have ha0 : 0 < a := lt_min one_pos (div_pos hε hM0)
  have haK : (a : ℝ≥0∞) * K ≤ ε := by
    rw [← ENNReal.coe_toNNReal hK, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc a * K.toNNReal ≤ ε / M * M := by
          gcongr
          · exact min_le_right _ _
          · rw [hM]; exact le_add_of_nonneg_right zero_le_one
      _ = ε := div_mul_cancel₀ ε hM0.ne'
  calc lagrangian P R F m lam Qm ≤ lagrangian P R F m lam Q' + a * K :=
        hmix a ha0 (min_le_left _ _)
    _ ≤ _ := by gcongr

end Ramp

namespace Skeleton

open DerivationLaw BranchingGap ClassInvariantLaw Ramp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The flat-base identities over a repeat measure**: below the radius of convergence, for every
law `Q` on the derivations from `s`, `KL(Q ‖ P_x) = −H(Q) + ln(1/x)·E_Q|τ| + ln C_s(x)`, and the
penalised objective over any repeat measure, at every strength `λ`, against any history and stage
size reads `L_λ(Q) = −H(Q) + ln(1/x)·E_Q|τ| + λ·r(Q) + ln C_s(x)`, both in `EReal`. Here `G` is
productive and preconditioned at `s`, and `x > 0`. -/
theorem rampFlatBase_objective_eq (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s) (x : ℝ) (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s)) {κ : Type*}
    (hist : Occupancy.DrawFamily (G.Derivation s) κ) (nj : ℕ)
    (Q : ProbabilityMeasure (G.Derivation s)) :
    ((InformationTheory.discreteRelEntropy (Q : Measure (G.Derivation s))
        (Pm : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) =
      -(((CountableResidual.treeEntropy G
            (fun τ => (Q : Measure (G.Derivation s)) {τ})).toReal : ℝ) : EReal) +
        ((Real.log (1 / x) : ℝ) : EReal) *
          ((∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(Q : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) +
        ((Real.log (sizeTransform G G.unitCharge x s).toReal : ℝ) : EReal) ∧
    ∀ lam : ℝ≥0,
      ((lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Q : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) =
        -(((CountableResidual.treeEntropy G
              (fun τ => (Q : Measure (G.Derivation s)) {τ})).toReal : ℝ) : EReal) +
          ((Real.log (1 / x) : ℝ) : EReal) *
            ((∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(Q : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) +
          (((lam : ℝ≥0∞) * R.perDraw hist (Q : Measure (G.Derivation s)) nj : ℝ≥0∞) :
            EReal) +
          ((Real.log (sizeTransform G G.unitCharge x s).toReal : ℝ) : EReal) := by
  have h := flatLaw_discreteRelEntropy_eq hG hpre hx hxw hPm (Q : Measure (G.Derivation s))
  refine ⟨h, fun lam => ?_⟩
  rw [lagrangian_eq, EReal.coe_ennreal_add, h]
  exact add_right_comm _ _ _

/-- **The size-uniform law with a given size law, at the flat base, over a repeat measure.** Below
the radius of convergence, for every law `Q` on the derivations from `s` there is a law uniform
within every size with the size law of `Q`; every such law is no farther from the flat law than `Q`,
and, when every earlier stage's law of the history gives equal mass to any two derivations of one
size, it has no larger per-draw reading than `Q` over any repeat measure. Here `G` is productive and
preconditioned at `s` and the size parameter `x` of the flat base is strictly positive. -/
theorem rampFlatBase_sizeUniform_le (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s) (x : ℝ) (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s)) (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j) (nj : ℕ) :
    ∀ Q : ProbabilityMeasure (G.Derivation s),
      (∃ Q' : ProbabilityMeasure (G.Derivation s),
        (∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
            (Q' : Measure (G.Derivation s)) {τ} = (Q' : Measure (G.Derivation s)) {τ'}) ∧
        ∀ n : ℕ, (Q' : Measure (G.Derivation s)) {τ | nodeCount τ = n} =
          (Q : Measure (G.Derivation s)) {τ | nodeCount τ = n}) ∧
      ∀ Q' : ProbabilityMeasure (G.Derivation s),
        (∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
            (Q' : Measure (G.Derivation s)) {τ} = (Q' : Measure (G.Derivation s)) {τ'}) →
        (∀ n : ℕ, (Q' : Measure (G.Derivation s)) {τ | nodeCount τ = n} =
          (Q : Measure (G.Derivation s)) {τ | nodeCount τ = n}) →
        InformationTheory.discreteRelEntropy (Q' : Measure (G.Derivation s)) (Pm : Measure
            (G.Derivation s)) ≤
          InformationTheory.discreteRelEntropy (Q : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ∧
        ((∀ i < j, ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
            (law i : Measure (G.Derivation s)) {τ} =
              (law i : Measure (G.Derivation s)) {τ'}) →
          R.perDraw hist (Q' : Measure (G.Derivation s)) nj ≤
            R.perDraw hist (Q : Measure (G.Derivation s)) nj) := by
  intro Q
  obtain ⟨hP0, hPu⟩ := flatLaw_pos_uniform hG hpre hx hxw hPm
  have hfin : ∀ n : ℕ, (nodeCount ⁻¹' {n} : Set (G.Derivation s)).Finite := fun n =>
    Set.finite_coe_iff.1 (Skeleton.finite_fiber_nodeCount G n)
  refine ⟨?_, fun Q' hQ'u hQ'm => ⟨?_, fun huni => ?_⟩⟩
  · obtain ⟨Q', hcl, hmass, hu⟩ := exists_isClosureMember_classMasses
      (Pm : Measure (G.Derivation s)) nodeCount hP0 hPu (Q : Measure (G.Derivation s))
    have := hcl.isProbabilityMeasure
    exact ⟨⟨Q', this⟩, hu, hmass⟩
  · exact ClassInvariantLaw.discreteRelEntropy_le_of_classUniform _ _ _ nodeCount hP0 hPu hQ'u hQ'm
  · subst hhist
    exact R.perDraw_le_of_classUniform
      (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i) nodeCount hfin
      (fun k _ τ τ' h => huni k.1 k.2 τ τ' h) _ _ hQ'u hQ'm nj

/-- **At the flat base the untruncated projection minimises over all laws, over every repeat
measure.** Below the radius of convergence, against the history of a stage on checkpoints with slack
whose earlier laws give equal mass to any two derivations of one size, the untruncated projection at
every strength `λ` has a penalised objective no larger than that of any law on the derivations from
`s`, not only of the members of the family. Here `G` is productive and preconditioned at `s`, the
size parameter `x` of the flat base is strictly positive and `nj` is the draw count of the stage. -/
theorem rampFlatBase_untruncatedProjection_lagrangian_le (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s) (x : ℝ) (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (huni : ∀ i < j, ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
        (law i : Measure (G.Derivation s)) {τ} = (law i : Measure (G.Derivation s)) {τ'}) :
    ∀ (lam : ℝ≥0) (Q : ProbabilityMeasure (G.Derivation s)),
      lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (truncatedProjection Pm nodeCount ⊤ R hist nj lam : Measure (G.Derivation s)) ≤
        lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Q : Measure (G.Derivation s)) := by
  intro lam Q
  have hFprob : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  have hmin := isMinimizer_truncatedProjection Pm R nodeCount ⊤ hFprob hm lam
  have hmin' : IsMinimizer (Pm : Measure (G.Derivation s)) nodeCount R hist nj lam
      (truncatedProjection Pm nodeCount ⊤ R hist nj lam) :=
    ⟨(isMember_truncatedSize_top_iff _ _ _).1 hmin.1,
      fun Q' h => hmin.2 Q' ((isMember_truncatedSize_top_iff _ _ _).2 h)⟩
  obtain ⟨hP0, hPu⟩ := flatLaw_pos_uniform hG hpre hx hxw hPm
  obtain ⟨Q', hcl, hmass, hu⟩ := exists_isClosureMember_classMasses
    (Pm : Measure (G.Derivation s)) nodeCount hP0 hPu (Q : Measure (G.Derivation s))
  have := hcl.isProbabilityMeasure
  obtain ⟨-, hle⟩ := rampFlatBase_sizeUniform_le G s hG hpre x hx hxw Pm hPm R N law j
    hist hhist nj Q
  obtain ⟨h1, h2⟩ := hle ⟨Q', this⟩ hu hmass
  calc _ ≤ lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam Q' :=
        hmin'.lagrangian_le_of_isClosureMember hFprob hm hcl
    _ ≤ _ := by
      rw [lagrangian_eq, lagrangian_eq]
      exact add_le_add h1 (by gcongr; exact h2 huni)

end Skeleton

end PricedGrammars

end PenalisedObjective

/-! ### A base not uniform within a size -/

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy RepeatPenalty

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-- **A minimiser of the penalised objective over all laws is class-uniform.** Let `P₀` be a
probability law that charges every outcome and gives equal mass to any two outcomes of one class,
the classes finite; let the laws of the history be probability laws with the same property, and
let the stage have at least one draw. If the probability law `Q` has the least penalised objective
against `P₀` among all probability laws, then `Q` gives equal mass to any two outcomes of one
class. -/
theorem classUniform_of_forall_lagrangian_le (P₀ : Measure T) [IsProbabilityMeasure P₀]
    (cls : T → ι) (hfin : ∀ c, (cls ⁻¹' {c}).Finite) (hP0 : ∀ τ, P₀ {τ} ≠ 0)
    (hP : ∀ τ τ', cls τ = cls τ' → P₀ {τ} = P₀ {τ'}) (R : RepeatMeasure T)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hFc : ∀ k ∈ F.stages, ∀ τ τ' : T, cls τ = cls τ' → F.law k {τ} = F.law k {τ'})
    {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0) (Q : ProbabilityMeasure T)
    (hmin : ∀ Q' : ProbabilityMeasure T, lagrangian P₀ R F m lam Q ≤ lagrangian P₀ R F m lam Q') :
    ∀ τ τ', cls τ = cls τ' → (Q : Measure T) {τ} = (Q : Measure T) {τ'} := by
  obtain ⟨Q', hcl, hmass, hu⟩ := exists_isClosureMember_classMasses P₀ cls hP0 hP (Q : Measure T)
  have := hcl.isProbabilityMeasure
  have h1 := discreteRelEntropy_le_of_classUniform P₀ (Q : Measure T) Q' cls hP0 hP hu hmass
  have h2 := R.perDraw_le_of_classUniform hF cls hfin hFc (Q : Measure T) Q' hu hmass m
  have hle : lagrangian P₀ R F m lam Q' ≤ lagrangian P₀ R F m lam Q := by
    rw [lagrangian_eq, lagrangian_eq]
    gcongr
  -- the objective of `Q` is finite
  have hfinite : lagrangian P₀ R F m lam Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hmin ⟨P₀, inferInstance⟩)
    rw [lagrangian_eq, ProbabilityMeasure.coe_mk, InformationTheory.discreteRelEntropy_self,
      zero_add]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top P₀ hm)
  have hQfin : InformationTheory.discreteRelEntropy (Q : Measure T) P₀ ≠ ⊤ := by
    rw [lagrangian_eq] at hfinite
    exact (ENNReal.add_ne_top.1 hfinite).1
  by_cases hne : (Q : Measure T) = Q'
  · intro τ τ' h
    rw [hne]
    exact hu τ τ' h
  exfalso
  set a : ℝ≥0 := 1 / 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha]; exact NNReal.half_lt_self one_ne_zero
  have hsum : (a : ℝ≥0∞) + ((1 - a : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le ha1.le, ENNReal.coe_one]
  have hmixp : IsProbabilityMeasure (a • (Q : Measure T) + (1 - a) • Q') :=
    RepeatMeasure.isProbabilityMeasure_mix _ _ ha1.le
  have h3 := discreteRelEntropy_mix_lt P₀ hne hQfin (ne_top_of_le_ne_top hQfin h1) ha0 ha1
  have h4 := R.perDraw_mix_le hF (Q : Measure T) Q' ha1.le m
  refine absurd (hmin ⟨_, hmixp⟩) (not_le.2 ?_)
  rw [ProbabilityMeasure.coe_mk, lagrangian_eq, lagrangian_eq]
  have hd : InformationTheory.discreteRelEntropy (a • (Q : Measure T) + (1 - a) • Q') P₀ <
      InformationTheory.discreteRelEntropy (Q : Measure T) P₀ := by
    refine h3.trans_le ?_
    calc _ ≤ a * InformationTheory.discreteRelEntropy (Q : Measure T) P₀ +
          ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.discreteRelEntropy (Q : Measure T) P₀ := by
          gcongr
      _ = _ := by rw [← add_mul, hsum, one_mul]
  have hr : R.perDraw F (a • (Q : Measure T) + (1 - a) • Q') m ≤ R.perDraw F Q m := by
    refine h4.trans ?_
    calc _ ≤ a * R.perDraw F (Q : Measure T) m +
          ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw F (Q : Measure T) m := by gcongr
      _ = _ := by rw [← add_mul, hsum, one_mul]
  exact ENNReal.add_lt_add_of_lt_of_le
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top _ hm)) hd (by gcongr)

/-- **A class-uniform member has a class-uniform base**: if a member of the class-invariant family
of a probability law `P` gives equal mass to any two outcomes of one class, so does `P`. -/
theorem classUniform_of_isMember {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    {Q : Measure T} (h : IsMember P cls Q)
    (hQ : ∀ τ τ', cls τ = cls τ' → Q {τ} = Q {τ'}) :
    ∀ τ τ', cls τ = cls τ' → P {τ} = P {τ'} := by
  obtain ⟨f, hf, hZ, rfl⟩ := h
  intro τ τ' hc
  have h1 := hQ τ τ' hc
  rw [factorLaw_singleton, factorLaw_singleton, hc] at h1
  have h2 := (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 hZ)
    (ENNReal.inv_ne_top.2 (classNormalizer_ne_zero P cls hf))).1 h1
  exact (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 (hf _).ne') ENNReal.coe_ne_top).1 h2

end Ramp

namespace Skeleton

open Ramp DerivationLaw ClassInvariantLaw

/-- **At a base not uniform within a size the ramp is not the most varied law.** Let the base `P`,
any probability law on the derivations from `s`, give different masses to two derivations of one
size; let `P₀` be a reference law that charges every derivation and is uniform within every size;
let the checkpoints have slack and the laws of the earlier stages be uniform within every size. Then
at every strength `λ` some law on the derivations has a smaller penalised objective against `P₀`
than the untruncated ramp of `P`. -/
theorem exists_lagrangian_lt_truncatedProjection {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (P P₀ : ProbabilityMeasure (G.Derivation s))
    {τ₁ τ₂ : G.Derivation s} (hsize : nodeCount τ₁ = nodeCount τ₂)
    (hne : (P : Measure (G.Derivation s)) {τ₁} ≠ (P : Measure (G.Derivation s)) {τ₂})
    (hP0 : ∀ τ, (P₀ : Measure (G.Derivation s)) {τ} ≠ 0)
    (hPu : ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (P₀ : Measure (G.Derivation s)) {τ} = (P₀ : Measure (G.Derivation s)) {τ'})
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (j : ℕ) (huni : ∀ i < j, ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (law i : Measure (G.Derivation s)) {τ} = (law i : Measure (G.Derivation s)) {τ'})
    (lam : ℝ≥0) :
    ∃ Q : ProbabilityMeasure (G.Derivation s),
      lagrangian (P₀ : Measure (G.Derivation s)) R (StageClock.earlierStages N law j)
          (StageClock.stageDrawCount N (N (j + 1)) j) lam (Q : Measure (G.Derivation s)) <
        lagrangian (P₀ : Measure (G.Derivation s)) R (StageClock.earlierStages N law j)
          (StageClock.stageDrawCount N (N (j + 1)) j) lam
          (truncatedProjection P nodeCount ⊤ R (StageClock.earlierStages N law j)
            (StageClock.stageDrawCount N (N (j + 1)) j) lam : Measure (G.Derivation s)) := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm := hN.stageDrawCount_pos j
  by_contra h
  push Not at h
  have hfin : ∀ n : ℕ, (nodeCount ⁻¹' {n} : Set (G.Derivation s)).Finite := fun n =>
    Set.finite_coe_iff.1 (Skeleton.finite_fiber_nodeCount G n)
  have hu := classUniform_of_forall_lagrangian_le (P₀ : Measure (G.Derivation s)) nodeCount hfin
    hP0 hPu R hF (fun k _ τ τ' h' => huni k.1 k.2 τ τ' h') hm lam _ h
  have hmem := (isMember_truncatedSize_top_iff _ _ _).1
    (isMinimizer_truncatedProjection P R nodeCount ⊤ hF hm lam).1
  exact hne (classUniform_of_isMember hmem hu τ₁ τ₂ hsize)

end Skeleton

end PricedGrammars
