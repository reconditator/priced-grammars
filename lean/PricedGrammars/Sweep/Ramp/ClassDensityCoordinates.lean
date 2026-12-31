/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# Class densities of the closure on a finite set of outcomes

On a finite set of outcomes, against a base law charging every outcome, the laws of the closure
of the class-invariant family are exactly the laws `Q{τ} = g(cls τ)·P{τ}` of the nonnegative class
densities `g` (one number per class of some outcome) normalised by `Σ_τ g(cls τ)·P{τ} = 1`. These
densities form a compact set (closed, and bounded by `1/P{τ_c}` on each class), and in them the
relative entropy from the base has a closed form that is continuous. These are the finite-set
ingredients of the least-reading projection of `RampLeastReadingFinite`: compactness of the
closure in density coordinates and a continuous objective on it. The file also records that a
mixture `a·P + (1 − a)·Q` of the base with a member `Q` of the closure is a member for `a > 0`, and
that on a finite set the repeat fraction of a run is at least `1 − |T|/N`.

## Main results

* `RepeatPenalty.one_sub_card_div_le_repeatFraction` — `rep ≥ 1 − |T| / N`.
* `RepeatPenalty.isMember_mix_self` — a mixture with the base at positive weight is a member.
* `RepeatPenalty.classDensity_mem_of_isClosureMember`, `classDensity_factorLaw_rangeFactor`,
  `isClosureMember_rangeFactor` — the closure is the set of laws of the class densities.
* `RepeatPenalty.isCompact_densitySet`, `continuous_densityRelEntropy`,
  `discreteRelEntropy_factorLaw_rangeFactor` — compactness, and the continuous closed form of the
  relative entropy.

## Modeling decisions

* **Class densities as coordinates.** A law of the closure is read through its class density
  `classDensity P Q cls`, the ratio `Q{τ_c}/P{τ_c}` at a chosen outcome of each class, and is
  recovered as the law of the class factor `rangeFactor cls g`; the density lives in the
  finite-dimensional space of functions on the classes of the outcomes, where compactness is
  available.
* **Hypotheses.** A finite set of outcomes and a finite base measure; the identification of the
  closure with the densities and their compactness need the base to charge every outcome. The
  mixture membership is stated on any countable set, for a probability base and a weight
  `0 < a ≤ 1`.
* **Laws named, not built.** Every law here is a member of the closure NAMED by its factor;
  nothing edits a probability.

## Scope

Only the ingredients on a finite set of outcomes are proved here: the density coordinates, their
compactness, the closed form and continuity of the relative entropy, the mixture membership and the
finite-set lower bound on the repeat fraction. No projection is named or constructed here: the
existence and uniqueness of the least-reading projection over a repeat measure, and the limit of
the penalised projection as the strength grows, are `RampLeastReadingFinite`. Nothing here treats
an infinite set of outcomes.

## Tags

least-reading projection, compactness, relative entropy, class density, class-invariant family
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RepeatPenalty

open ClassInvariantLaw Occupancy

/-- **A value below every mixture tends to the endpoint**: if `a ≤ ε·b + (1 − ε)·c` for every
`ε ∈ (0, 1)`, then `a ≤ c`. -/
lemma le_of_forall_mix_le {a b c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ ε * b + (1 - ε) * c) : a ≤ c := by
  have hlim : Tendsto (fun ε : ℝ => ε * b + (1 - ε) * c) (𝓝[>] 0) (𝓝 c) := by
    have hc : Continuous fun ε : ℝ => ε * b + (1 - ε) * c := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact h ε hε.1 hε.2

open Classical in
/-- **The class factor of a class density**: the density `g c`, clipped at `0`, on each class `c`
of some outcome, and `0` on the classes of no outcome. -/
noncomputable def rangeFactor {T ι : Type*} (cls : T → ι) (g : Set.range cls → ℝ) (c : ι) : ℝ≥0 :=
  if h : c ∈ Set.range cls then (g ⟨c, h⟩).toNNReal else 0

/-- The class factor of a class density at the class of an outcome. -/
lemma rangeFactor_apply_cls {T ι : Type*} (cls : T → ι) (g : Set.range cls → ℝ) (τ : T) :
    rangeFactor cls g (cls τ) = (g ⟨cls τ, Set.mem_range_self τ⟩).toNNReal := by
  rw [rangeFactor, dif_pos (Set.mem_range_self τ)]

/-- **Mixtures in `ℝ≥0∞` read in `ℝ`**: `x ≤ a·y + (1 − a)·z` at finite `y`, `z` gives the same
inequality between the real values. -/
lemma toReal_le_mix {x y z : ℝ≥0∞} (hy : y ≠ ⊤) (hz : z ≠ ⊤) {a : ℝ≥0}
    (h : x ≤ a * y + ((1 - a : ℝ≥0) : ℝ≥0∞) * z) :
    x.toReal ≤ a * y.toReal + ((1 - a : ℝ≥0) : ℝ) * z.toReal := by
  have hy' := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) hy
  have hz' := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := 1 - a)) hz
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy', hz'⟩) h
  rwa [ENNReal.toReal_add hy' hz', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at this

/-- **A mixture of the base with a member of the closure is a member of the family**: at a weight
`0 < a ≤ 1` on the base, a probability law, the mixture factor `a + (1 − a)·f/Z_f` is positive on
every class. -/
theorem isMember_mix_self {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {ι : Type*} {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    {Q : Measure T} (hQ : IsClosureMember P cls Q) {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ClassInvariantLaw.IsMember P cls (a • P + (1 - a) • Q) := by
  obtain ⟨f, h0, htop, rfl⟩ := hQ
  have h1 : ClassInvariantLaw.classNormalizer P cls 1 = 1 := by rw [classNormalizer_one,
      measure_univ]
  have heq : a • P + (1 - a) • ClassInvariantLaw.factorLaw P cls f =
      ClassInvariantLaw.factorLaw P cls (mixFactor P cls a 1 f) := by
    rw [← mix_factorLaw_eq P cls ha1 (by rw [h1]; exact one_ne_zero)
      (by rw [h1]; exact ENNReal.one_ne_top) h0 htop, factorLaw_one]
  refine ⟨mixFactor P cls a 1 f, fun c => ?_, ?_, heq⟩
  · simp only [mixFactor, Pi.one_apply, h1, ENNReal.toNNReal_one, mul_one, div_one]
    exact add_pos_of_pos_of_nonneg ha0 zero_le
  · rw [classNormalizer_mixFactor P cls ha1 (by rw [h1]; exact one_ne_zero)
      (by rw [h1]; exact ENNReal.one_ne_top) h0 htop]
    exact ENNReal.one_ne_top

section Densities

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] {ι κ : Type*}

/-! ### Finite sets of outcomes -/

omit [MeasurableSingletonClass T] in
/-- **At most `|T|` distinct outcomes**: `𝔼 U ≤ |T|` on a finite set. -/
lemma expectedDistinct_le_card (F : DrawFamily T κ) : F.expectedDistinct ≤ Fintype.card T := by
  rw [DrawFamily.expectedDistinct_eq, tsum_fintype]
  calc ∑ τ, (1 - F.missProb τ) ≤ ∑ _τ : T, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun τ _ => tsub_le_self
    _ = Fintype.card T := by simp

omit [MeasurableSingletonClass T] in
/-- **The repeat fraction on a finite set** is at least `1 − |T| / N`: at most `|T|` outcomes can
be distinct among `N` draws. -/
theorem one_sub_card_div_le_repeatFraction (F : DrawFamily T κ) :
    1 - (Fintype.card T : ℝ) / F.drawCount ≤ F.repeatFraction := by
  rw [DrawFamily.repeatFraction_eq]
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (expectedDistinct_le_card F)
  rw [ENNReal.toReal_natCast] at h
  have := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) F.drawCount)
  linarith

/-! ### Class densities -/

/-- **The class densities of the closure of the family**: nonnegative densities on the classes of
the outcomes, normalised against the base, `Σ_τ g(cls τ)·P{τ} = 1`. -/
def densitySet (P : Measure T) (cls : T → ι) : Set (Set.range cls → ℝ) :=
  {g | (∀ c, 0 ≤ g c) ∧ ∑ τ, g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal = 1}

/-- **The class density of a law against the base**, read at a chosen outcome of each class of
some outcome: `Q{τ_c} / P{τ_c}`. JUNK VALUE: `0` where `P{τ_c} = 0`. -/
noncomputable def classDensity (P Q : Measure T) (cls : T → ι) (c : Set.range cls) : ℝ :=
  (Q {c.2.choose} / P {c.2.choose}).toReal

/-- **The relative entropy at a class density**, in closed form:
`Σ_τ P{τ}·(g ln g − g + 1)` at `g = g(cls τ)`. -/
noncomputable def densityRelEntropy (P : Measure T) (cls : T → ι) (g : Set.range cls → ℝ) :
    ℝ≥0∞ :=
  ∑ τ, ENNReal.ofReal ((P {τ}).toReal *
    (g ⟨cls τ, Set.mem_range_self τ⟩ * Real.log (g ⟨cls τ, Set.mem_range_self τ⟩) -
      g ⟨cls τ, Set.mem_range_self τ⟩ + 1))

omit [MeasurableSingletonClass T] in
/-- The relative entropy at a class density is continuous in the density. -/
lemma continuous_densityRelEntropy (P : Measure T) (cls : T → ι) :
    Continuous (densityRelEntropy P cls) := by
  unfold densityRelEntropy
  refine continuous_finsetSum _ fun τ _ => ENNReal.continuous_ofReal.comp ?_
  exact continuous_const.mul (((Real.continuous_mul_log.comp (continuous_apply _)).sub
    (continuous_apply _)).add continuous_const)

variable {P : Measure T} {cls : T → ι}

omit [MeasurableSingletonClass T] in
/-- The normaliser of the class factor of a class density of the closure is one. Here the base is a
finite measure. -/
lemma classNormalizer_rangeFactor [IsFiniteMeasure P] {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) : ClassInvariantLaw.classNormalizer P cls (rangeFactor cls g) = 1
        := by
  rw [ClassInvariantLaw.classNormalizer_eq, tsum_fintype]
  have hterm : ∀ τ, (rangeFactor cls g (cls τ) : ℝ≥0∞) * P {τ} =
      ENNReal.ofReal (g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal) := fun τ => by
    rw [rangeFactor_apply_cls, ENNReal.ofReal_mul (hg.1 _),
      ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => mul_nonneg (hg.1 _) ENNReal.toReal_nonneg),
    hg.2, ENNReal.ofReal_one]

/-- The point masses of the law of a class density of the closure: `g(cls τ)·P{τ}`. Here the base is
a finite measure. -/
lemma factorLaw_rangeFactor_singleton [IsFiniteMeasure P] {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) (τ : T) :
    ClassInvariantLaw.factorLaw P cls (rangeFactor cls g) {τ} =
      ENNReal.ofReal (g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal) := by
  rw [ClassInvariantLaw.factorLaw_singleton, classNormalizer_rangeFactor hg, inv_one, one_mul,
      rangeFactor_apply_cls,
    ENNReal.ofReal_mul (hg.1 _), ENNReal.ofReal_toReal (measure_ne_top P _)]
  rfl

/-- The point masses of the law of a class density of the closure, in `ℝ`. Here the base is a finite
measure. -/
lemma toReal_factorLaw_rangeFactor_singleton [IsFiniteMeasure P] {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) (τ : T) :
    (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g) {τ}).toReal =
      g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal := by
  rw [factorLaw_rangeFactor_singleton hg,
    ENNReal.toReal_ofReal (mul_nonneg (hg.1 _) ENNReal.toReal_nonneg)]

omit [MeasurableSingletonClass T] in
/-- **The law of a class density of the closure is a member of the closure.** -/
lemma isClosureMember_rangeFactor [IsFiniteMeasure P] {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) : IsClosureMember P cls (ClassInvariantLaw.factorLaw P cls
        (rangeFactor cls g)) :=
  ⟨_, by rw [classNormalizer_rangeFactor hg]; exact one_ne_zero,
    by rw [classNormalizer_rangeFactor hg]; exact ENNReal.one_ne_top, rfl⟩

/-- **The class density of the law of a class density of the closure is that density.** Here the
base is a finite measure charging every outcome. -/
lemma classDensity_factorLaw_rangeFactor [IsFiniteMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    {g : Set.range cls → ℝ} (hg : g ∈ densitySet P cls) :
    classDensity P (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g)) cls = g := by
  funext c
  have hc : (⟨cls c.2.choose, Set.mem_range_self _⟩ : Set.range cls) = c :=
    Subtype.ext c.2.choose_spec
  have hp : (P {c.2.choose}).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hP _) (measure_ne_top P _)).ne'
  rw [classDensity, ENNReal.toReal_div, toReal_factorLaw_rangeFactor_singleton hg, hc,
    mul_div_cancel_right₀ _ hp]

/-- **Every member of the closure is the law of its class density**, which is a class density of the
closure. Here the base is a finite measure charging every outcome. -/
theorem classDensity_mem_of_isClosureMember [IsFiniteMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    {Q : Measure T} (hQ : IsClosureMember P cls Q) :
    classDensity P Q cls ∈ densitySet P cls ∧
      Q = ClassInvariantLaw.factorLaw P cls (rangeFactor cls (classDensity P Q cls)) := by
  obtain ⟨f, h0, htop, rfl⟩ := hQ
  have hprob := isProbabilityMeasure_factorLaw P cls f h0 htop
  have hval : ∀ τ, classDensity P (ClassInvariantLaw.factorLaw P cls f) cls ⟨cls τ,
      Set.mem_range_self τ⟩ =
      ((ClassInvariantLaw.classNormalizer P cls f)⁻¹ * f (cls τ)).toReal := fun τ => by
    set τ₀ := (Set.mem_range_self (f := cls) τ).choose with hτ₀
    have hcls : cls τ₀ = cls τ := (Set.mem_range_self (f := cls) τ).choose_spec
    rw [classDensity, factorLaw_singleton_div P cls f (hP τ₀) (measure_ne_top P _), hcls,
      div_eq_mul_inv, mul_comm]
  have hnonneg : ∀ c, 0 ≤ classDensity P (ClassInvariantLaw.factorLaw P cls f) cls c := fun c
      => ENNReal.toReal_nonneg
  have hmass : ∀ τ, classDensity P (ClassInvariantLaw.factorLaw P cls f) cls ⟨cls τ,
      Set.mem_range_self τ⟩ *
      (P {τ}).toReal = (ClassInvariantLaw.factorLaw P cls f {τ}).toReal := fun τ => by
    simp only [hval, ClassInvariantLaw.factorLaw_singleton, ← mul_assoc, ENNReal.toReal_mul]
  have hmem : classDensity P (ClassInvariantLaw.factorLaw P cls f) cls ∈ densitySet P cls := by
    refine ⟨hnonneg, ?_⟩
    simp_rw [hmass]
    exact ((hasSum_fintype _).unique (hasSum_toReal_measure_singleton (ClassInvariantLaw.factorLaw P
        cls f)))
  refine ⟨hmem, Measure.ext_iff_singleton.2 fun τ => ?_⟩
  rw [factorLaw_rangeFactor_singleton hmem, hmass, ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [MeasurableSingletonClass T] in
/-- **The class densities of the closure form a compact set** against a finite base measure charging
every outcome: they are closed, and bounded by `1 / P{τ_c}` on each class. -/
theorem isCompact_densitySet (P : Measure T) [IsFiniteMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    (cls : T → ι) : IsCompact (densitySet P cls) := by
  have h1 : IsClosed {g : Set.range cls → ℝ | ∀ c, 0 ≤ g c} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
  have h2 : IsClosed {g : Set.range cls → ℝ |
      ∑ τ, g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal = 1} :=
    isClosed_eq (continuous_finsetSum _ fun τ _ => (continuous_apply _).mul continuous_const)
      continuous_const
  refine (isCompact_univ_pi fun c : Set.range cls =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1 / (P {c.2.choose}).toReal)).of_isClosed_subset
      (h1.inter h2) ?_
  intro g hg c _
  refine ⟨hg.1 c, ?_⟩
  have hp : 0 < (P {c.2.choose}).toReal := ENNReal.toReal_pos (hP _) (measure_ne_top P _)
  rw [le_div_iff₀ hp]
  have hc : (⟨cls c.2.choose, Set.mem_range_self _⟩ : Set.range cls) = c :=
    Subtype.ext c.2.choose_spec
  calc g c * (P {c.2.choose}).toReal =
        g ⟨cls c.2.choose, Set.mem_range_self _⟩ * (P {c.2.choose}).toReal := by rw [hc]
    _ ≤ ∑ τ, g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal :=
        Finset.single_le_sum (f := fun τ => g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal)
          (fun τ _ => mul_nonneg (hg.1 _) ENNReal.toReal_nonneg) (Finset.mem_univ _)
    _ = 1 := hg.2

/-- **The relative entropy of the law of a class density of the closure** from the base is its
closed form. Here the base is a finite measure. -/
lemma discreteRelEntropy_factorLaw_rangeFactor [IsFiniteMeasure P] {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) :
    InformationTheory.discreteRelEntropy (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g)) P
        = densityRelEntropy P cls g := by
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv, tsum_fintype,
      densityRelEntropy]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [toReal_factorLaw_rangeFactor_singleton hg]
  exact InformationTheory.klTerm_mul_self (hg.1 _) ENNReal.toReal_nonneg

end Densities

end RepeatPenalty

end PricedGrammars
