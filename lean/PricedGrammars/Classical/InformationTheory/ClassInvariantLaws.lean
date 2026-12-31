/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!# Laws that agree with a base law within every class

Fix a law `P` on a countable set with measurable points and a class map `cls : T → ι`. A class
factor `f : ι → ℝ≥0` rescales every outcome by the factor of its class and renormalises: the law
`Q{τ} = P{τ}·f(cls τ) / Z_f`, with normaliser `Z_f = Σ_τ f(cls τ)·P{τ}`. Such a law agrees with `P`
within every class of nonzero factor (`Q(· | c) = P(· | c)`) and is determined by its class masses
`q_c = Z_f⁻¹·f_c·p_c`. The class-invariant family of `P` is the set of these laws at strictly
positive factors of finite normaliser. The file computes the point and class masses of such a law,
shows that its relative entropy from `P` is the relative entropy of the class masses, and that among
laws with given class masses the one uniform within every class is closest to a base uniform within
every class.

A typical class map is a size `sz : T → ℕ`, or the size truncated at a level `J`
(`ClassInvariantLaw.truncatedSize`). The closure of the family allows factors `f ≥ 0` that are
not zero on every class of positive base mass. Beyond the masses and the relative-entropy
identity, the file proves structural facts about the family: the densities of its members, its
closure under mixtures, finiteness of the relative entropy over finitely many classes, per-class
ratio and tail bounds, and a closure member with prescribed class masses. The relative entropy
`InformationTheory.discreteRelEntropy` of two laws on a countable set is declared in
`PricedGrammars.Classical.InformationTheory.DataProcessing`.

## Main definitions

* `ClassInvariantLaw.classNormalizer P cls f` — the normaliser `Z_f = Σ_τ f(cls τ)·P{τ}` in
  `ℝ≥0∞`.
* `ClassInvariantLaw.factorLaw P cls f` — the law `P{τ}·f(cls τ) / Z_f`.
* `ClassInvariantLaw.IsMember P cls Q` — `Q` is the law of a strictly positive class factor of
  finite normaliser (membership in the class-invariant family of `P`).
* `ClassInvariantLaw.IsClosureMember P cls Q` — membership in the closure of the family (factors
  `≥ 0`, `Z_f` neither `0` nor `⊤`); membership in the family itself (factors `> 0`) is
  `ClassInvariantLaw.IsMember`.
* `ClassInvariantLaw.truncatedSize sz J` — the size class `min (sz τ) J` in `ℕ∞`.
* `ClassInvariantLaw.mixFactor P cls a f₁ f₂` — the class factor of a mixture.

## Main results

* `ClassInvariantLaw.factorLaw_singleton`, `ClassInvariantLaw.factorLaw_preimage_singleton` —
  the point masses `Z_f⁻¹·f(cls τ)·P{τ}` and the class masses `Z_f⁻¹·f_c·p_c`, for every factor
  `f ≥ 0` (the junk values of the inverse included).
* `ClassInvariantLaw.discreteRelEntropy_factorLaw` — `KL(Q_f ‖ P) = Σ_c klTerm(q_c, p_c)` for a
  finite base and every factor `f ≥ 0`: within a class the ratio `Q{τ}/P{τ}` is constant, so the
  log-sum inequality is an equality.
* `ClassInvariantLaw.discreteRelEntropy_le_of_classUniform` — against a finite base charging
  every outcome and giving equal mass to any two outcomes of one class, a probability law `Q'`
  with the same property and the class masses of a finite law `Q` has `KL(Q' ‖ P) ≤ KL(Q ‖ P)`.
* `ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range` — over finitely many classes
  every member of the family of a probability base has finite relative entropy from it.
* `ClassInvariantLaw.factorLaw_apply_of_forall_eq` — on any set inside one class `c` the law
  is `Z_f⁻¹·f_c` times the base (any factor `f ≥ 0`, any normaliser, the junk inverse values
  included).
* `ClassInvariantLaw.isProbabilityMeasure_factorLaw`, `IsClosureMember.isProbabilityMeasure`,
  `IsMember.isProbabilityMeasure` — the members are probability laws.
* `ClassInvariantLaw.factorLaw_one`, `isMember_self` — the unit factor gives the base.
* `ClassInvariantLaw.isMember_truncatedSize_iff` — the family over `truncatedSize sz J` is the
  size family with factors constant from `J` on; `isMember_truncatedSize_top_iff` — at `J = ⊤` it
  is the size family; `IsMember.of_truncatedSize` — the truncated family is inside it.
* `ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw` — a probability law that is the
  law of a class factor has a nonzero normaliser.
* `ClassInvariantLaw.factorLaw_singleton_div`, `factorLaw_singleton_mem` — the density of a
  law with a class factor, and density bounds from factor bounds;
  `ClassInvariantLaw.IsMember.exists_density` — a member has a class-constant density against
  the base; `ClassInvariantLaw.IsMember.exists_density_bounds_truncatedSize` — a member of the
  family truncated at a finite level has density between two positive finite constants.
* `ClassInvariantLaw.IsMember.mix`, `ClassInvariantLaw.IsClosureMember.mix` — the family and its
  closure are closed under mixtures of weight `a ∈ [0, 1]`.
* `ClassInvariantLaw.preimage_truncatedSize_top_singleton` — at `J = ⊤` the truncated size
  class `n` is the size class `n`; `ClassInvariantLaw.isMember_truncatedSize_of_forall_lt` — when
  every size lies below the level, a member of the family is a member of the truncated family.
* `ClassInvariantLaw.finite_range_truncatedSize` — at a finite level the truncated sizes are
  finitely many (with `ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range` a member of the
  truncated family has finite relative entropy);
  `ClassInvariantLaw.eq_of_discreteRelEntropy_eq_zero` — a zero relative entropy forces the law.
* `ClassInvariantLaw.IsMember.measure_eq_density_mul` — a member scales every set inside a class by
  that class's density; `ClassInvariantLaw.IsMember.measure_class_inter_le` — a per-class ratio
  bound passes from the base to every member; `ClassInvariantLaw.measure_tail_le` — under a
  probability law a geometric per-class bound `C ρ^n` on a set in the class `n`, with `C ≥ 0` and
  `0 ≤ ρ ≤ 1`, sums to a tail bound beyond any class.
* `ClassInvariantLaw.IsMember.of_truncatedSize_le` — a member of the family truncated at `J'`
  is a member of the family truncated at any `J ≥ J'`.
* `ClassInvariantLaw.exists_isClosureMember_classMasses` — for a probability base that charges
  every outcome and gives equal mass to any two outcomes of one class, every probability law
  `Q` has a closure member with the class masses of `Q`, which is also constant on each class.
* `ClassInvariantLaw.tsum_eq_tsum_tsum_indicator` — a sum over outcomes in `ℝ≥0∞` regrouped
  class by class; `ClassInvariantLaw.tsum_indicator_mul_eq_of_proportional` — on a set `A` of
  finite base mass where two laws are proportional to a base `P`, their coincidence mass on `A`
  is `Q(A)·Q'(A)·(Σ_{τ∈A} P{τ}²) / P(A)²`.
* `ClassInvariantLaw.measure_preimage_singleton_eq_tsum`, `ClassInvariantLaw.tsum_mul_comp_cls` —
  a class mass is the sum of its point masses, and `Σ_τ P{τ}·φ(cls τ) = Σ_c P(cls⁻¹{c})·φ c`.
* `ClassInvariantLaw.exists_isMember_truncatedSize_measure_singleton_le` — for a probability
  base under which infinitely many sizes carry mass, and every `K`, some member of the size family
  that is a member of every truncation from a level `J₀` on has every point mass at most `1/K`.

## Modeling decisions

* **Countable outcomes with measurable points**, so a law is its point masses; the relative
  entropy is `InformationTheory.discreteRelEntropy`, in `[0, ∞]`.
* **Factors in `ℝ≥0`, normaliser in `ℝ≥0∞`.** `factorLaw P cls f = Z_f⁻¹ • P.withDensity
  (f ∘ cls)`. JUNK VALUE: the zero measure when `Z_f` is `0` or `⊤`. The family takes strictly
  positive factors of finite normaliser; the factor's values on classes of zero base mass do not
  affect the law.
* **A law named by a formula.** `factorLaw` names a target law; nothing here generates from it.
* **One class map.** Every object takes a class map `cls : T → ι`: the size family is
  `cls = sz`, the family truncated at `J` is `cls = truncatedSize sz J` (`J : ℕ∞`, `J = ⊤` meaning
  no truncation), and the saturated class of the truncated family is one class like any other.
* **The closure.** It takes nonnegative factors whose normaliser is neither `0` nor `⊤` ("not all
  zero" is read on the classes of positive base mass); at such a factor the law is a probability
  law.
* **Relative entropy in `ℝ≥0∞`.** `discreteRelEntropy` reads `InformationTheory.discDiv`
  on the point masses: it is `⊤` when the divergence is infinite and never a junk `0`, so it can
  enter an objective to be minimised.
* **The family is a set of laws.** The class-invariant family of `P` is the set of laws
  `ClassInvariantLaw.factorLaw P cls f` over strictly positive factors `f` of finite normaliser.
  It contains `P` (`ClassInvariantLaw.isMember_self`) and is closed under mixtures
  (`ClassInvariantLaw.IsMember.mix`); its closure, over nonnegative factors, is closed under
  mixtures as well (`ClassInvariantLaw.IsClosureMember.mix`).

## Scope

Objects, their unfolding, the identities that certify them, and the structural facts listed above
(densities, mixtures, finiteness of the relative entropy over finitely many classes, per-class ratio
and tail bounds, a closure member with prescribed class masses, and the class-by-class coincidence
mass of two laws proportional to a base on a set of finite base mass). Besides that closure member,
one more is shown to exist: a member with point masses at most `1/K`, under a probability base with
infinitely many sizes of positive mass
(`ClassInvariantLaw.exists_isMember_truncatedSize_measure_singleton_le`); nothing here proves that a
member with any other prescribed property exists, or that a minimiser over the family exists or is
unique.

## References

* S. Kullback, *Information Theory and Statistics*, Wiley, 1959 (the chain rule of the relative
  entropy and its equality case for a sufficient partition).
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. 3 (1975), 146–158.

## Tags

Kullback–Leibler divergence, class-invariant family, class factor, relative entropy, log-sum
inequality, size truncation
-/

@[expose] public section
section -- fold block

open MeasureTheory InformationTheory

open scoped ENNReal NNReal

namespace ClassInvariantLaw

/-- **The normaliser of a class factor** `f`: `Z_f = Σ_τ f(cls τ)·P{τ}`, the `P`-mean of the
factor read at the class of the outcome (`Σ_c f_c·p_c`, `p_c` the base mass of class `c`), in
`ℝ≥0∞`. -/
noncomputable def classNormalizer {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) : ENNReal :=
  ∑' τ, (f (cls τ) : ℝ≥0∞) * P {τ}

/-- **The law with class factor `f`**: `Q{τ} = P{τ}·f(cls τ) / Z_f`, the law that agrees with `P`
within every class of nonzero factor (`Q(· | c) = P(· | c)`) and puts mass `p_c f_c / Z_f` on class
`c`, with `Z_f` the normaliser and `p_c` the base mass of the class. JUNK VALUE: the zero measure
when `Z_f` is `0` or `⊤`.

The definition names a law by a formula. -/
noncomputable def factorLaw {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) : MeasureTheory.Measure T :=
  (classNormalizer P cls f)⁻¹ • P.withDensity fun τ => (f (cls τ) : ℝ≥0∞)

/-- **The class masses of the law with a class factor**: `q_c = Z_f⁻¹·(f_c·p_c)`, with `p_c` the
base mass of the class `c`, `q_c` its mass under the law and `Z_f` the normaliser. -/
lemma factorLaw_preimage_singleton {T : Type*} [MeasurableSpace T] {ι : Type*}
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T) (cls : T → ι)
    (f : ι → NNReal) (c : ι) : (ClassInvariantLaw.factorLaw P cls f : Set
    T → ENNReal) (cls ⁻¹' {c}) = (ClassInvariantLaw.classNormalizer P cls
    f)⁻¹ * ((↑(f c) : ENNReal) * (P : Set T → ENNReal) (cls ⁻¹' {c})) := by
  rw [factorLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.of_discrete, smul_eq_mul,
    setLIntegral_congr_fun MeasurableSet.of_discrete (g := fun _ => (f c : ℝ≥0∞))
      (fun τ hτ => by rw [Set.mem_preimage, Set.mem_singleton_iff] at hτ; rw [hτ]),
    setLIntegral_const]

/-- **The point masses of the law with a class factor**: `Q{τ} = Z_f⁻¹·(f(cls τ)·P{τ})`, with `P`
the base, `Q` the law of the factor `f` and `Z_f` its normaliser. -/
lemma factorLaw_singleton {T : Type*} [MeasurableSpace T] {ι : Type*} [MeasurableSingletonClass T]
    (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) (τ : T) :
    (ClassInvariantLaw.factorLaw P cls f : Set T → ENNReal) {τ} =
    (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * ((↑(f (cls τ)) :
    ENNReal) * (P : Set T → ENNReal) {τ}) := by
  rw [factorLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton τ),
    lintegral_singleton, smul_eq_mul]

/-- **The relative entropy of a member is the relative entropy of its class masses**:
`KL(Q_f ‖ P) = Σ_c klTerm(q_c, p_c)`, the divergence of the class laws. Here the base `P` is a
finite measure, `Q_f` is the law of the factor `f`, and `q_c`, `p_c` are the class masses of `Q_f`
and `P`. Within a class the ratio `Q{τ}/P{τ}` is constant, so the log-sum inequality
`InformationTheory.discDiv_coverSum_le` is an equality. Unconditional in the factor (at a normaliser
`0` or `⊤` both sides read the zero law). -/
theorem discreteRelEntropy_factorLaw {T : Type*} [MeasurableSpace T] {ι : Type*}
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsFiniteMeasure P] (cls : T → ι) (f : ι → NNReal) :
    InformationTheory.discreteRelEntropy
    (ClassInvariantLaw.factorLaw P cls f) P =
    InformationTheory.discDiv (fun c
        ↦ (ClassInvariantLaw.factorLaw
    P cls f : Set T → ENNReal) (cls ⁻¹' {c})) fun c ↦ (P : Set T → ENNReal) (cls ⁻¹' {c}) := by
  set r : ι → ℝ := fun c => ((classNormalizer P cls f)⁻¹ * (f c : ℝ≥0∞)).toReal with hr
  have hr0 : ∀ c, 0 ≤ r c := fun c => ENNReal.toReal_nonneg
  set g : T → ℝ≥0∞ := fun τ =>
    ENNReal.ofReal (r (cls τ) * Real.log (r (cls τ)) - r (cls τ) + 1) * P {τ} with hg
  have hleft : discreteRelEntropy (factorLaw P cls f) P = ∑' τ, g τ := by
    refine tsum_congr fun τ => ?_
    change InformationTheory.klTerm (factorLaw P cls f {τ}).toReal (P {τ}).toReal = g τ
    rw [factorLaw_singleton, ← mul_assoc, ENNReal.toReal_mul, klTerm_mul_self (hr0 _)
      ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top P _), mul_comm]
  have hfibre : ∀ c, P (cls ⁻¹' {c}) = ∑' τ : {x // cls x = c}, P {(τ : T)} := fun c => by
    have h := tsum_measure_preimage_singleton (μ := P) (f := (id : T → T)) (s := cls ⁻¹' {c})
      (Set.to_countable _) fun _ _ => measurableSet_singleton _
    exact h.symm
  rw [hleft, InformationTheory.discDiv, ← InformationTheory.tsum_coverSum g cls]
  refine tsum_congr fun c => ?_
  rw [factorLaw_preimage_singleton, ← mul_assoc, ENNReal.toReal_mul, klTerm_mul_self (hr0 _)
    ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top P _), InformationTheory.coverSum, hfibre,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [hg, mul_comm]
  simp only [τ.2]

/-- Unfolding the normaliser of a class factor. -/
lemma classNormalizer_eq {T : Type*} [MeasurableSpace T] {ι : Type*} (P : MeasureTheory.Measure T)
    (cls : T → ι) (f : ι → NNReal) : ClassInvariantLaw.classNormalizer P
    cls f = ∑' (τ : T), (↑(f (cls τ)) : ENNReal) * (P : Set T → ENNReal) {τ} := rfl

open scoped BigOperators in
/-- **A law uniform within every class is no farther from a base uniform within every class than any
law with the same class masses**: `KL(Q' ‖ P) ≤ KL(Q ‖ P)` when `P` charges every outcome, `P` and
`Q'` give equal mass to any two outcomes of one class, and `Q'`, `Q` have the same class masses.
Here `P` and `Q` are finite measures and `Q'` is a probability law. -/
theorem discreteRelEntropy_le_of_classUniform {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} (P Q Q' : MeasureTheory.Measure T)
    [MeasureTheory.IsFiniteMeasure P] [MeasureTheory.IsFiniteMeasure Q]
    [MeasureTheory.IsProbabilityMeasure Q'] (cls : T → ι)
    (hP0 : ∀ (τ : T), (P : Set T → ENNReal) {τ} ≠ (0 : ENNReal))
    (hP : ∀ (τ τ' : T), cls τ = cls τ' → (P : Set T → ENNReal) {τ} = (P : Set T → ENNReal) {τ'})
    (hQ' : ∀ (τ τ' : T), cls τ = cls τ' → (Q' : Set T → ENNReal) {τ} = (Q' : Set T → ENNReal) {τ'})
    (hmass : ∀ (c : ι), (Q' : Set T → ENNReal) (cls ⁻¹' {c}) = (Q : Set T → ENNReal) (cls ⁻¹' {c}))
        :
    InformationTheory.discreteRelEntropy Q' P ≤
    InformationTheory.discreteRelEntropy Q P := by
  classical
  set g : T → ℝ≥0 := fun τ => (Q' {τ} / P {τ}).toNNReal with hg
  have hgτ : ∀ τ, (g τ : ℝ≥0∞) * P {τ} = Q' {τ} := fun τ => by
    rw [hg, ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) (hP0 τ)),
      ENNReal.div_mul_cancel (hP0 τ) (measure_ne_top _ _)]
  set f : ι → ℝ≥0 := fun c => if h : ∃ τ, cls τ = c then g h.choose else 0 with hf
  have hfτ : ∀ τ, f (cls τ) = g τ := fun τ => by
    have h : ∃ τ', cls τ' = cls τ := ⟨τ, rfl⟩
    simp only [hf, dif_pos h, hg, hP _ _ h.choose_spec, hQ' _ _ h.choose_spec]
  have hmul : ∀ τ, Q' {τ} = f (cls τ) * P {τ} := fun τ => by rw [hfτ, hgτ]
  have hZ : classNormalizer P cls f = 1 := by
    rw [classNormalizer_eq, ← tsum_congr fun τ => (hmul τ),
      InformationTheory.tsum_measure_singleton, measure_univ]
  have hQeq : factorLaw P cls f = Q' := Measure.ext_of_singleton fun τ => by
    rw [factorLaw_singleton, hZ, inv_one, one_mul, hmul]
  rw [← hQeq, discreteRelEntropy_factorLaw, hQeq, discreteRelEntropy_eq]
  have e1 : (fun c => Q' (cls ⁻¹' {c})) = InformationTheory.coverSum (fun τ => Q {τ}) cls :=
    funext fun c => by rw [hmass, measure_preimage_singleton_eq_coverSum]
  have e2 : (fun c => P (cls ⁻¹' {c})) = InformationTheory.coverSum (fun τ => P {τ}) cls :=
    funext fun c => measure_preimage_singleton_eq_coverSum P cls c
  rw [e1, e2]
  exact InformationTheory.discDiv_coverSum_le cls _ _
    (by rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _)
    (by rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _)

/-- **Membership in the class-invariant family** of `P` over the class map `cls`: `Q` is the law
with some strictly positive class factor `f` of finite normaliser (`factorLaw`). Its members agree
with `P` within every class and are determined by their class masses. The factor's values on
classes of zero base mass do not affect the law. -/
def IsMember {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) (Q : MeasureTheory.Measure T) : Prop :=
  ∃ f : ι → ℝ≥0, (∀ c, 0 < f c) ∧ classNormalizer P cls f ≠ ⊤ ∧ Q = factorLaw P cls f

open Filter Topology in
/-- **Over finitely many classes every member has finite relative entropy.** Here the base is a
probability law. -/
theorem discreteRelEntropy_ne_top_of_finite_range {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} {P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure P] {cls : T → ι} (hfin : (Set.range cls).Finite)
    {Q : MeasureTheory.Measure T}
    (hQ : ClassInvariantLaw.IsMember P cls Q) :
    InformationTheory.discreteRelEntropy Q P ≠ ⊤ := by
  obtain ⟨f, hf, hZ, rfl⟩ := hQ
  rw [discreteRelEntropy_factorLaw, InformationTheory.discDiv, tsum_eq_sum (s := hfin.toFinset)
    fun c hc => ?_]
  · refine ENNReal.sum_ne_top.2 fun c _ => ?_
    rcases le_or_gt (factorLaw P cls f (cls ⁻¹' {c})).toReal 0 with hq | hq
    · rw [InformationTheory.klTerm_of_nonpos hq]
      exact ENNReal.ofReal_ne_top
    · have hne : factorLaw P cls f (cls ⁻¹' {c}) ≠ 0 := fun h0 => by
        rw [h0, ENNReal.toReal_zero] at hq; exact lt_irrefl _ hq
      have hp : P (cls ⁻¹' {c}) ≠ 0 := fun h0 => hne (by
        rw [factorLaw_preimage_singleton, h0, mul_zero, mul_zero])
      rw [InformationTheory.klTerm_of_pos hq (ENNReal.toReal_pos hp (measure_ne_top _ _))]
      exact ENNReal.ofReal_ne_top
  · have hempty : cls ⁻¹' {c} = ∅ := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hc (hfin.mem_toFinset.2 ⟨τ, h⟩)
    rw [hempty, measure_empty, measure_empty, ENNReal.toReal_zero,
      InformationTheory.klTerm_of_nonpos le_rfl, ENNReal.ofReal_zero]

end ClassInvariantLaw

end -- fold block

-- the closure of the family and the truncated size class
section -- fold block

open MeasureTheory

open scoped ENNReal NNReal


namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] {ι : Type*}

/-! ### The law with a class factor -/

/-- Unfolding the law with a class factor. -/
lemma factorLaw_eq (P : Measure T) (cls : T → ι) (f : ι → ℝ≥0) :
    ClassInvariantLaw.factorLaw P cls f =
      (ClassInvariantLaw.classNormalizer P cls f)⁻¹ • P.withDensity fun τ => (f (cls τ) : ℝ≥0∞)
          := rfl

/-- Two class factors that agree on the classes of every outcome have the same normaliser. -/
lemma classNormalizer_congr (P : Measure T) {κ : Type*} {cls : T → ι} {cls' : T → κ}
    {f : ι → ℝ≥0} {f' : κ → ℝ≥0} (h : ∀ τ, f (cls τ) = f' (cls' τ)) :
    ClassInvariantLaw.classNormalizer P cls f = ClassInvariantLaw.classNormalizer P cls' f' := by
  simp only [ClassInvariantLaw.classNormalizer, h]

/-- Two class factors that agree on the classes of every outcome give the same law. -/
lemma factorLaw_congr (P : Measure T) {κ : Type*} {cls : T → ι} {cls' : T → κ}
    {f : ι → ℝ≥0} {f' : κ → ℝ≥0} (h : ∀ τ, f (cls τ) = f' (cls' τ)) :
    ClassInvariantLaw.factorLaw P cls f = ClassInvariantLaw.factorLaw P cls' f' := by
  simp only [ClassInvariantLaw.factorLaw, classNormalizer_congr P h, h]

/-! ### The family, its closure and its truncation -/

/-- **Membership in the closure of the family**: `Q` is the law with some class factor `f ≥ 0`
that is not zero on every class of positive base mass (`Z_f ≠ 0`) and has finite normaliser.
Members of the closure may give a class zero mass. -/
def IsClosureMember (P : Measure T) (cls : T → ι) (Q : Measure T) : Prop :=
  ∃ f : ι → ℝ≥0, ClassInvariantLaw.classNormalizer P cls f ≠ 0 ∧ ClassInvariantLaw.classNormalizer P
      cls f ≠ ⊤ ∧
    Q = ClassInvariantLaw.factorLaw P cls f

/-- **The size class truncated at `J`**: `min (sz τ) J` in `ℕ∞`. The class `J` collects every
outcome of size at least `J` (the saturated class); at `J = ⊤` nothing is truncated. The family
over `truncatedSize sz J` is the family over `sz` with factors constant from `J` on
(`isMember_truncatedSize_iff`). JUNK: at `J = 0` there is one class, and for a probability base
the family is `{P}`. -/
noncomputable def truncatedSize (sz : T → ℕ) (J : ℕ∞) (τ : T) : ℕ∞ :=
  min (sz τ : ℕ∞) J

omit [MeasurableSpace T] in
/-- Unfolding the truncated size class. -/
lemma truncatedSize_eq (sz : T → ℕ) (J : ℕ∞) (τ : T) :
    truncatedSize sz J τ = min (sz τ : ℕ∞) J := rfl

omit [MeasurableSpace T] in
/-- At `J = ⊤` nothing is truncated. -/
@[simp]
lemma truncatedSize_top (sz : T → ℕ) : truncatedSize sz ⊤ = fun τ => (sz τ : ℕ∞) := by
  funext τ
  exact min_top_right _

/-- **The untruncated family is the size family**. -/
lemma isMember_truncatedSize_top_iff (P : Measure T) (sz : T → ℕ) (Q : Measure T) :
    ClassInvariantLaw.IsMember P (truncatedSize sz ⊤) Q ↔ ClassInvariantLaw.IsMember P sz Q := by
  constructor
  · rintro ⟨f, hpos, hZ, rfl⟩
    have h : ∀ τ, f (truncatedSize sz ⊤ τ) = (fun n : ℕ => f n) (sz τ) := fun τ => by
      rw [truncatedSize_top]
    exact ⟨fun n => f n, fun n => hpos _,
      by rwa [← classNormalizer_congr P (cls := truncatedSize sz ⊤) (cls' := sz) (f := f) h],
      factorLaw_congr P (cls := truncatedSize sz ⊤) (cls' := sz) (f := f) h⟩
  · rintro ⟨f, hpos, hZ, rfl⟩
    have h : ∀ τ, f (sz τ) = (fun e : ℕ∞ => f e.toNat) (truncatedSize sz ⊤ τ) := fun τ => by
      simp
    exact ⟨fun e => f e.toNat, fun e => hpos _,
      by rwa [← classNormalizer_congr P (cls := sz) (cls' := truncatedSize sz ⊤) (f := f) h],
      factorLaw_congr P (cls := sz) (cls' := truncatedSize sz ⊤) (f := f) h⟩

/-- **The truncated family is the family with factors constant from `J` on**: `Q` is a member over
`truncatedSize sz J` exactly when it is the law of a strictly positive size factor `f` of finite
normaliser with `f n = f J` for every `n ≥ J`. -/
lemma isMember_truncatedSize_iff (P : Measure T) (sz : T → ℕ) (J : ℕ) (Q : Measure T) :
    ClassInvariantLaw.IsMember P (truncatedSize sz J) Q ↔
      ∃ f : ℕ → ℝ≥0, (∀ n, 0 < f n) ∧ (∀ n, J ≤ n → f n = f J) ∧
        ClassInvariantLaw.classNormalizer P sz f ≠ ⊤ ∧ Q = ClassInvariantLaw.factorLaw P sz f := by
  constructor
  · rintro ⟨f, hpos, hZ, rfl⟩
    refine ⟨fun n => f (min (n : ℕ∞) J), fun n => hpos _, fun n hn => ?_, hZ, rfl⟩
    change f (min (n : ℕ∞) J) = f (min (J : ℕ∞) J)
    rw [min_eq_right (Nat.cast_le.2 hn), min_self]
  · rintro ⟨f, hpos, hconst, hZ, rfl⟩
    have h : ∀ τ, f (sz τ) = (fun e : ℕ∞ => f e.toNat) (truncatedSize sz J τ) := fun τ => by
      rcases le_total (sz τ) J with hle | hle
      · simp [truncatedSize, min_eq_left (Nat.cast_le.2 hle)]
      · simp [truncatedSize, min_eq_right (Nat.cast_le.2 hle), hconst _ hle]
    exact ⟨fun e => f e.toNat, fun e => hpos _,
      by rwa [← classNormalizer_congr P (cls := sz) (cls' := truncatedSize sz J) (f := f) h],
      factorLaw_congr P (cls := sz) (cls' := truncatedSize sz J) (f := f) h⟩

/-- A member of the truncated family is a member of the size family. -/
lemma IsMember.of_truncatedSize {P : Measure T} {sz : T → ℕ} {J : ℕ∞} {Q : Measure T}
    (h : ClassInvariantLaw.IsMember P (truncatedSize sz J) Q) : ClassInvariantLaw.IsMember P sz Q
        := by
  obtain ⟨f, hpos, hZ, rfl⟩ := h
  exact ⟨fun n => f (min (n : ℕ∞) J), fun n => hpos _, hZ, rfl⟩

/-! ### Relative entropy -/

variable [MeasurableSingletonClass T] [Countable T]

/-- The total mass of the law with a class factor is `Z_f⁻¹·Z_f`, with `Z_f` the normaliser. -/
lemma factorLaw_univ (P : Measure T) (cls : T → ι) (f : ι → ℝ≥0) :
    ClassInvariantLaw.factorLaw P cls f Set.univ = (ClassInvariantLaw.classNormalizer P cls f)⁻¹
        * ClassInvariantLaw.classNormalizer P cls f := by
  rw [ClassInvariantLaw.factorLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
    lintegral_countable', smul_eq_mul, ClassInvariantLaw.classNormalizer]

/-- **The law with a class factor is a probability law** when its normaliser is neither `0` nor
`⊤`. -/
lemma isProbabilityMeasure_factorLaw (P : Measure T) (cls : T → ι) (f : ι → ℝ≥0)
    (h0 : ClassInvariantLaw.classNormalizer P cls f ≠ 0) (htop : ClassInvariantLaw.classNormalizer P
        cls f ≠ ⊤) :
    IsProbabilityMeasure (ClassInvariantLaw.factorLaw P cls f) :=
  ⟨by rw [factorLaw_univ, ENNReal.inv_mul_cancel h0 htop]⟩

/-- The normaliser of the unit factor is the total mass of the base. -/
lemma classNormalizer_one (P : Measure T) (cls : T → ι) :
    ClassInvariantLaw.classNormalizer P cls 1 = P Set.univ := by
  simpa [ClassInvariantLaw.classNormalizer] using (lintegral_countable' (μ := P) fun _ => (1 :
      ℝ≥0∞)).symm

/-- **The unit factor gives the base back**, when the base is a probability law. -/
lemma factorLaw_one (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι) :
    ClassInvariantLaw.factorLaw P cls 1 = P := by
  rw [ClassInvariantLaw.factorLaw, classNormalizer_one, measure_univ, inv_one, one_smul]
  convert withDensity_one (μ := P) using 2
  funext τ
  simp

/-- A factor that is strictly positive on every class has a nonzero normaliser against a
probability law. -/
lemma classNormalizer_ne_zero (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι)
    {f : ι → ℝ≥0} (hf : ∀ c, 0 < f c) : ClassInvariantLaw.classNormalizer P cls f ≠ 0 := by
  intro h
  rw [ClassInvariantLaw.classNormalizer, ENNReal.tsum_eq_zero] at h
  have hP : ∀ τ, P {τ} = 0 := fun τ =>
    (mul_eq_zero.1 (h τ)).resolve_left (ENNReal.coe_ne_zero.2 (hf (cls τ)).ne')
  have h1 := classNormalizer_one P cls
  rw [measure_univ, ClassInvariantLaw.classNormalizer] at h1
  simp [hP] at h1

/-- **The base is a member of its own family** (the unit factor), when the base is a probability
law. -/
lemma isMember_self (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι) :
    ClassInvariantLaw.IsMember P cls P :=
  ⟨1, fun _ => one_pos, by rw [classNormalizer_one]; exact measure_ne_top P _,
    (factorLaw_one P cls).symm⟩

/-- A member of the family is a member of its closure, when the base is a probability law. -/
lemma IsMember.isClosureMember {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    {Q : Measure T} (h : ClassInvariantLaw.IsMember P cls Q) : IsClosureMember P cls Q := by
  obtain ⟨f, hpos, hZ, rfl⟩ := h
  exact ⟨f, classNormalizer_ne_zero P cls hpos, hZ, rfl⟩

/-- A member of the closure is a probability law. -/
lemma IsClosureMember.isProbabilityMeasure {P : Measure T} {cls : T → ι} {Q : Measure T}
    (h : IsClosureMember P cls Q) : IsProbabilityMeasure Q := by
  obtain ⟨f, h0, hZ, rfl⟩ := h
  exact isProbabilityMeasure_factorLaw P cls f h0 hZ

/-- A member of the family of a probability law is a probability law. -/
lemma IsMember.isProbabilityMeasure {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    {Q : Measure T} (h : ClassInvariantLaw.IsMember P cls Q) : IsProbabilityMeasure Q :=
  (IsMember.isClosureMember h).isProbabilityMeasure

/-! ### The relative entropy of a member is its class masses' -/

open Filter Topology in
/-- **The density of a law with a class factor** at an outcome of nonzero finite base mass:
`Q{τ}/P{τ} = f(cls τ)/Z_f`, with `P` the base, `Q` the law of the factor and `Z_f` its normaliser.
-/
lemma factorLaw_singleton_div {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {ι : Type*} (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) {τ : T}
    (h0 : (P : Set T → ENNReal) {τ} ≠ (0 : ENNReal)) (htop : (P : Set T → ENNReal) {τ} ≠ ⊤) :
    (ClassInvariantLaw.factorLaw P cls f : Set T → ENNReal) {τ} / (P :
    Set T → ENNReal) {τ} = (↑(f (cls τ)) : ENNReal) /
    ClassInvariantLaw.classNormalizer P cls f := by
  rw [ClassInvariantLaw.factorLaw_singleton, ← mul_assoc, ENNReal.mul_div_cancel_right h0 htop,
      mul_comm,
    div_eq_mul_inv]

/-- **The point masses of a law with a class factor on a class**: on the class `c` the law is the
base times the constant `Z_f⁻¹·f_c`, with `Z_f` the normaliser. -/
lemma factorLaw_singleton_of_mem {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {ι : Type*} (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) {c : ι} {τ : T}
    (hτ : cls τ = c) : (ClassInvariantLaw.factorLaw P cls f : Set T →
    ENNReal)
    {τ} = (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * (↑(f c) :
    ENNReal) * (P : Set T → ENNReal) {τ} := by
  rw [ClassInvariantLaw.factorLaw_singleton, hτ, mul_assoc]

end ClassInvariantLaw

open Filter Topology ClassInvariantLaw in
/-- **Two finite measures at relative entropy zero are equal.** -/
theorem ClassInvariantLaw.eq_of_discreteRelEntropy_eq_zero {T : Type*} [MeasurableSpace T]
    [Countable T]
    {Q R : MeasureTheory.Measure T} [MeasureTheory.IsFiniteMeasure Q]
    [MeasureTheory.IsFiniteMeasure R]
    (h : InformationTheory.discreteRelEntropy Q R = (0 : ENNReal)) : Q =
    R := by
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv, ENNReal.tsum_eq_zero] at h
  refine Measure.ext_of_singleton fun τ => ?_
  have := (InformationTheory.klTerm_eq_zero_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1
    (h τ)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

open Filter Topology ClassInvariantLaw in
/-- **Below the level, the truncated family is the family**: when every outcome has size below
`J`, a member of the size family is a member of the family truncated at `J` (its factor may be
frozen from `J` on without changing the law). -/
theorem ClassInvariantLaw.isMember_truncatedSize_of_forall_lt {T : Type*} [MeasurableSpace T]
    {P : MeasureTheory.Measure T} {sz : T → ℕ} {J : ℕ} (hJ : ∀ (τ : T), sz τ < J)
    {Q : MeasureTheory.Measure T}
    (hQ : ClassInvariantLaw.IsMember P sz Q) :
    ClassInvariantLaw.IsMember P
    (ClassInvariantLaw.truncatedSize sz (↑J : ℕ∞)) Q := by
  obtain ⟨f, hpos, hZ, rfl⟩ := hQ
  have hcongr : ∀ τ, f (sz τ) = (fun n => if n < J then f n else f J) (sz τ) := fun τ => by
    simp [hJ τ]
  refine (isMember_truncatedSize_iff P sz J _).2 ⟨fun n => if n < J then f n else f J,
    fun n => by dsimp only; split_ifs <;> exact hpos _, fun n hn => by simp [not_lt.2 hn], ?_,
    factorLaw_congr P hcongr⟩
  rwa [← classNormalizer_congr P hcongr]

/-- **The class factor of a mixture**: for two class factors `f₁`, `f₂` and a weight `a`, the factor
`a·f₁/Z₁ + (1 − a)·f₂/Z₂` (`Z_i` the normalisers); for `a ≤ 1` and both `Z_i` neither `0` nor `⊤`,
its law is the mixture `a·Q₁ + (1 − a)·Q₂` of the two laws and its normaliser is `1`. JUNK VALUE: a
term with `Z_i = 0` or `Z_i = ⊤` enters as `0`, and so does the second term at `a > 1` (`1 − a` is
truncated). -/
noncomputable def ClassInvariantLaw.mixFactor {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) (a : NNReal) (f₁ f₂ : ι → NNReal) : ι → NNReal :=
  fun c => a * f₁ c / (ClassInvariantLaw.classNormalizer P cls f₁).toNNReal +
    (1 - a) * f₂ c / (ClassInvariantLaw.classNormalizer P cls f₂).toNNReal

/-- Dividing by a finite nonzero `Z` read in `ℝ≥0`, in `ℝ≥0∞`: `x / Z.toNNReal = x·Z⁻¹`. -/
lemma ClassInvariantLaw.coe_div_toNNReal {Z : ENNReal} (h0 : Z ≠ (0 : ENNReal)) (htop : Z ≠ ⊤)
    (x : NNReal) : (↑(x / Z.toNNReal) : ENNReal) = (↑x : ENNReal) * Z⁻¹ := by
  rw [ENNReal.coe_div (ENNReal.toNNReal_pos h0 htop).ne', ENNReal.coe_toNNReal htop,
    div_eq_mul_inv]

/-- The mixture factor read in `ℝ≥0∞`. Here the normalisers of `f₁` and `f₂` are nonzero and finite.
-/
lemma ClassInvariantLaw.coe_mixFactor {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) (a : NNReal) {f₁ f₂ : ι → NNReal}
    (h₁0 : ClassInvariantLaw.classNormalizer P cls f₁ ≠ (0 : ENNReal))
    (h₁ : ClassInvariantLaw.classNormalizer P cls f₁ ≠ ⊤)
    (h₂0 : ClassInvariantLaw.classNormalizer P cls f₂ ≠ (0 : ENNReal))
    (h₂ : ClassInvariantLaw.classNormalizer P cls f₂ ≠ ⊤) (c : ι) :
    (↑(ClassInvariantLaw.mixFactor P cls a f₁ f₂ c) : ENNReal) = (↑a :
    ENNReal) * (ClassInvariantLaw.classNormalizer P cls f₁)⁻¹ * (↑(f₁ c)
    : ENNReal) + (↑((1 : NNReal) - a) : ENNReal) *
    (ClassInvariantLaw.classNormalizer P cls f₂)⁻¹ * (↑(f₂ c) : ENNReal)
    :=
    by
  rw [mixFactor, ENNReal.coe_add, coe_div_toNNReal h₁0 h₁, coe_div_toNNReal h₂0 h₂,
    ENNReal.coe_mul, ENNReal.coe_mul]
  ring

/-- **The normaliser of the mixture factor is `1`.** Here `a ≤ 1` and the normalisers of `f₁` and
`f₂` are nonzero and finite. -/
lemma ClassInvariantLaw.classNormalizer_mixFactor {T : Type*} [MeasurableSpace T] {ι : Type*}
    (P : MeasureTheory.Measure T) (cls : T → ι) {a : NNReal} (ha : a ≤ (1 : NNReal))
    {f₁ f₂ : ι → NNReal}
    (h₁0 : ClassInvariantLaw.classNormalizer P cls f₁ ≠ (0 : ENNReal))
    (h₁ : ClassInvariantLaw.classNormalizer P cls f₁ ≠ ⊤)
    (h₂0 : ClassInvariantLaw.classNormalizer P cls f₂ ≠ (0 : ENNReal))
    (h₂ : ClassInvariantLaw.classNormalizer P cls f₂ ≠ ⊤) :
    ClassInvariantLaw.classNormalizer P cls
    (ClassInvariantLaw.mixFactor P cls a f₁ f₂) = (1 : ENNReal) := by
  have hexp : ClassInvariantLaw.classNormalizer P cls (mixFactor P cls a f₁ f₂) =
      a * (ClassInvariantLaw.classNormalizer P cls f₁)⁻¹ * ClassInvariantLaw.classNormalizer P cls
          f₁ +
        ((1 - a : ℝ≥0) : ℝ≥0∞) * (ClassInvariantLaw.classNormalizer P cls f₂)⁻¹
            * ClassInvariantLaw.classNormalizer P cls f₂ := by
    rw [ClassInvariantLaw.classNormalizer]
    simp_rw [coe_mixFactor P cls a h₁0 h₁ h₂0 h₂, add_mul]
    rw [ENNReal.tsum_add, ClassInvariantLaw.classNormalizer, ClassInvariantLaw.classNormalizer,
        ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    congr 1 <;> exact tsum_congr fun τ => by ring
  rw [hexp, mul_assoc, ENNReal.inv_mul_cancel h₁0 h₁, mul_assoc, ENNReal.inv_mul_cancel h₂0 h₂,
    mul_one, mul_one, ← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one]

/-- **The mixture of two laws of the family is the law of the mixture factor.** Here the weight is
`a ≤ 1` and the normalisers of the factors `f₁` and `f₂` are nonzero and finite. -/
lemma ClassInvariantLaw.mix_factorLaw_eq {T : Type*} [MeasurableSpace T] {ι : Type*}
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T) (cls : T → ι)
    {a : NNReal} (ha : a ≤ (1 : NNReal)) {f₁ f₂ : ι → NNReal}
    (h₁0 : ClassInvariantLaw.classNormalizer P cls f₁ ≠ (0 : ENNReal))
    (h₁ : ClassInvariantLaw.classNormalizer P cls f₁ ≠ ⊤)
    (h₂0 : ClassInvariantLaw.classNormalizer P cls f₂ ≠ (0 : ENNReal))
    (h₂ : ClassInvariantLaw.classNormalizer P cls f₂ ≠ ⊤) : a •
    ClassInvariantLaw.factorLaw P cls f₁ + ((1 : NNReal) - a) •
    ClassInvariantLaw.factorLaw P cls f₂ =
    ClassInvariantLaw.factorLaw P cls
    (ClassInvariantLaw.mixFactor P cls a f₁ f₂) := by
  refine Measure.ext_of_singleton fun τ => ?_
  rw [Measure.add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
    ClassInvariantLaw.factorLaw_singleton, ClassInvariantLaw.factorLaw_singleton,
        ClassInvariantLaw.factorLaw_singleton,
    classNormalizer_mixFactor P cls ha h₁0 h₁ h₂0 h₂, inv_one, one_mul,
    coe_mixFactor P cls a h₁0 h₁ h₂0 h₂]
  ring

/-- **The family is closed under mixtures**: `a·Q₁ + (1 − a)·Q₂` is a member when `Q₁`, `Q₂` are and
`a ∈ [0, 1]` (its factor is `mixFactor`). Here the base is a probability law. -/
theorem ClassInvariantLaw.IsMember.mix {T : Type*} [MeasurableSpace T] {ι : Type*}
    [MeasurableSingletonClass T] [Countable T] {P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure P] {cls : T → ι} {Q₁ Q₂ : MeasureTheory.Measure T}
    (h₁ : ClassInvariantLaw.IsMember P cls Q₁)
    (h₂ : ClassInvariantLaw.IsMember P cls Q₂) {a : NNReal}
    (ha : a ≤ (1 : NNReal)) : ClassInvariantLaw.IsMember P cls (a • Q₁ +
    ((1 : NNReal) - a) • Q₂) := by
  obtain ⟨f₁, hf₁, hZ₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, hZ₂, rfl⟩ := h₂
  have hZ₁0 := classNormalizer_ne_zero P cls hf₁
  have hZ₂0 := classNormalizer_ne_zero P cls hf₂
  refine ⟨mixFactor P cls a f₁ f₂, fun c => ?_, ?_, mix_factorLaw_eq P cls ha hZ₁0 hZ₁ hZ₂0 hZ₂⟩
  · have hp₁ : 0 < (ClassInvariantLaw.classNormalizer P cls f₁).toNNReal := ENNReal.toNNReal_pos
        hZ₁0 hZ₁
    have hp₂ : 0 < (ClassInvariantLaw.classNormalizer P cls f₂).toNNReal := ENNReal.toNNReal_pos
        hZ₂0 hZ₂
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [mixFactor, zero_mul, zero_div, tsub_zero, one_mul, zero_add]
      exact div_pos (hf₂ c) hp₂
    · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (pos_iff_ne_zero.2 ha0) (hf₁ c)) hp₁)
        zero_le
  · rw [classNormalizer_mixFactor P cls ha hZ₁0 hZ₁ hZ₂0 hZ₂]
    exact ENNReal.one_ne_top

/-- **The closure of the family is closed under mixtures.** Here the weight `a` is at most `1`. -/
theorem ClassInvariantLaw.IsClosureMember.mix {T : Type*} [MeasurableSpace T] {ι : Type*}
    [MeasurableSingletonClass T] [Countable T] {P : MeasureTheory.Measure T} {cls : T → ι}
    {Q₁ Q₂ : MeasureTheory.Measure T}
    (h₁ : ClassInvariantLaw.IsClosureMember P cls Q₁)
    (h₂ : ClassInvariantLaw.IsClosureMember P cls Q₂) {a : NNReal}
    (ha : a ≤ (1 : NNReal)) : ClassInvariantLaw.IsClosureMember P cls (a
    • Q₁ + ((1 : NNReal) - a) • Q₂) := by
  obtain ⟨f₁, hZ₁0, hZ₁, rfl⟩ := h₁
  obtain ⟨f₂, hZ₂0, hZ₂, rfl⟩ := h₂
  refine ⟨mixFactor P cls a f₁ f₂, ?_, ?_, mix_factorLaw_eq P cls ha hZ₁0 hZ₁ hZ₂0 hZ₂⟩ <;>
    rw [classNormalizer_mixFactor P cls ha hZ₁0 hZ₁ hZ₂0 hZ₂]
  exacts [one_ne_zero, ENNReal.one_ne_top]

open Filter Topology in
/-- **Factor bounds are density bounds**: a factor between `a` and `b` at the class of `τ` gives
`a/Z_f·P{τ} ≤ Q{τ} ≤ b/Z_f·P{τ}`, with `P` the base, `Q` the law of the factor and `Z_f` its
normaliser. -/
lemma ClassInvariantLaw.factorLaw_singleton_mem {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] {ι : Type*} (P : MeasureTheory.Measure T) (cls : T → ι)
    (f : ι → NNReal) {a b : NNReal} (τ : T) (ha : a ≤ f (cls τ)) (hb : f (cls τ) ≤ b) : (↑a :
    ENNReal) / ClassInvariantLaw.classNormalizer P cls f * (P : Set T →
    ENNReal)
    {τ} ≤ (ClassInvariantLaw.factorLaw P cls f : Set T → ENNReal) {τ} ∧
    (ClassInvariantLaw.factorLaw P cls f : Set T → ENNReal) {τ} ≤ (↑b :
    ENNReal) / ClassInvariantLaw.classNormalizer P cls f * (P : Set T →
    ENNReal)
    {τ} := by
  rw [ClassInvariantLaw.factorLaw_singleton, div_eq_mul_inv, div_eq_mul_inv]
  constructor
  · calc (a : ℝ≥0∞) * (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * P {τ}
        = (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * ((a : ℝ≥0∞) * P {τ}) := by ring
      _ ≤ _ := by gcongr
  · calc (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * ((f (cls τ) : ℝ≥0∞) * P {τ})
        ≤ (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * ((b : ℝ≥0∞) * P {τ}) := by gcongr
      _ = _ := by ring

open Filter Topology in
/-- **A member of the family truncated at a finite level has a density bounded above and below**:
its factor takes finitely many values, all positive, so `c·P{τ} ≤ Q{τ} ≤ C·P{τ}` with `0 < c` and
`C < ∞` (`c`, `C` the least and the largest factor over the sizes `≤ J`, divided by the normaliser).
Here the base `P` is a probability law. -/
theorem ClassInvariantLaw.IsMember.exists_density_bounds_truncatedSize {T : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure P] {sz : T → ℕ} {J : ℕ} {Q : MeasureTheory.Measure T}
    (h : ClassInvariantLaw.IsMember P
    (ClassInvariantLaw.truncatedSize sz (↑J : ℕ∞)) Q) :
    ∃ c C, (0 : ENNReal) < c ∧ C ≠ ⊤ ∧ ∀ (τ : T), c * (P : Set T → ENNReal) {τ} ≤ (Q : Set T →
    ENNReal)
    {τ} ∧ (Q : Set T → ENNReal) {τ} ≤ C * (P : Set T → ENNReal) {τ} := by
  obtain ⟨f, hpos, hconst, hZ, rfl⟩ := (isMember_truncatedSize_iff P sz J Q).1 h
  have hne : (Finset.range (J + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩
  set a := (Finset.range (J + 1)).inf' hne f with ha
  set b := (Finset.range (J + 1)).sup f with hb
  have hZ0 : ClassInvariantLaw.classNormalizer P sz f ≠ 0 := classNormalizer_ne_zero P sz hpos
  have hmem : ∀ n, a ≤ f n ∧ f n ≤ b := fun n => by
    have hmin : min n J ∈ Finset.range (J + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le
      (min_le_right n J))
    have hfn : f n = f (min n J) := by
      rcases le_total n J with hnJ | hnJ
      · rw [min_eq_left hnJ]
      · rw [min_eq_right hnJ, hconst n hnJ]
    rw [hfn]
    exact ⟨Finset.inf'_le f hmin, Finset.le_sup (f := f) hmin⟩
  have ha0 : 0 < a := by
    rw [ha, Finset.lt_inf'_iff]
    exact fun n _ => hpos n
  refine ⟨(a : ℝ≥0∞) / ClassInvariantLaw.classNormalizer P sz f, (b : ℝ≥0∞)
      / ClassInvariantLaw.classNormalizer P sz f,
    ENNReal.div_pos (ENNReal.coe_ne_zero.2 ha0.ne') hZ,
    ENNReal.div_ne_top ENNReal.coe_ne_top hZ0, fun τ => ?_⟩
  exact factorLaw_singleton_mem P sz f τ (hmem _).1 (hmem _).2

open Filter Topology in
/-- **A probability law that is the law of a class factor has a nonzero normaliser**: with a zero
normaliser the law of the factor is the zero measure. -/
theorem ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw {T : Type*} [MeasurableSpace
    T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} {μ P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure μ] {cls : T → ι} {f : ι → NNReal}
    (h : μ = ClassInvariantLaw.factorLaw P cls f) :
    ClassInvariantLaw.classNormalizer P cls f ≠ (0 : ENNReal) := by
  intro hZ
  have h1 := factorLaw_univ P cls f
  rw [hZ, mul_zero, ← h, measure_univ] at h1
  exact one_ne_zero h1

open Filter Topology in
/-- The untruncated size class of `n` is the size class of `n`. -/
lemma ClassInvariantLaw.preimage_truncatedSize_top_singleton {T : Type*} (sz : T → ℕ) (n : ℕ) :
    ClassInvariantLaw.truncatedSize sz ⊤ ⁻¹' {(↑n : ℕ∞)} = sz ⁻¹' {n} :=
    by
  ext τ
  simp [truncatedSize_top]

open Filter Topology ClassInvariantLaw in
/-- The size classes truncated at a finite level are finitely many. -/
theorem ClassInvariantLaw.finite_range_truncatedSize {T : Type*} (sz : T → ℕ) (J : ℕ) : (Set.range
    (ClassInvariantLaw.truncatedSize sz (↑J : ℕ∞))).Finite := by
  refine ((Set.finite_Iic J).image (fun n : ℕ => (n : ℕ∞))).subset ?_
  rintro _ ⟨τ, rfl⟩
  refine ⟨min (sz τ) J, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
  change ((min (sz τ) J : ℕ) : ℕ∞) = min ((sz τ : ℕ) : ℕ∞) (J : ℕ∞)
  exact Nat.mono_cast.map_min

namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι : Type*}

/-- **A member has a class-constant density against a base that is a probability law**:
`Q{τ} = d(cls τ)·P{τ}` and `Q(cls⁻¹{c}) = d c·P(cls⁻¹{c})` for a finite density `d` on the classes
(`d = f/Z_f`). -/
lemma IsMember.exists_density {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    {Q : Measure T} (h : ClassInvariantLaw.IsMember P cls Q) :
    ∃ d : ι → ℝ≥0∞, (∀ c, d c ≠ ⊤) ∧ (∀ τ, Q {τ} = d (cls τ) * P {τ}) ∧
      ∀ c, Q (cls ⁻¹' {c}) = d c * P (cls ⁻¹' {c}) := by
  obtain ⟨f, hf, hZ, rfl⟩ := h
  refine ⟨fun c => (ClassInvariantLaw.classNormalizer P cls f)⁻¹ * f c, fun c => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (classNormalizer_ne_zero P cls hf)) ENNReal.coe_ne_top,
    fun τ => ?_, fun c => ?_⟩
  · rw [ClassInvariantLaw.factorLaw_singleton, mul_assoc]
  · rw [ClassInvariantLaw.factorLaw_preimage_singleton, mul_assoc]

open Filter in
/-- **A geometric per-size bound sums to a geometric tail**: if
`Q(|τ| = n, B) ≤ C ρ^n Q(|τ| = n)` for every size `n`, with `C ≥ 0` and `0 ≤ ρ ≤ 1`, then under
a probability law `Q(B, |τ| > m) ≤ C ρ^{m+1}`. -/
theorem measure_tail_le {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    (Q : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure Q] (cls : T → ℕ) (B : Set T)
    {C ρ : ℝ} (hC : (0 : ℝ) ≤ C) (hρ0 : (0 : ℝ) ≤ ρ) (hρ1 : ρ ≤ (1 : ℝ))
    (h : ∀ (n : ℕ), (Q : Set T → ENNReal) {τ | cls τ = n ∧ τ ∈ B} ≤ ENNReal.ofReal (C * ρ ^ n) * (Q
      : Set T → ENNReal) {τ | cls τ = n}) (m : ℕ) :
    (Q : Set T → ENNReal) {τ | τ ∈ B ∧ m < cls τ} ≤ ENNReal.ofReal (C * ρ ^ (m + (1 : ℕ))) :=
    by
  set A : Set T := {τ | τ ∈ B ∧ m < cls τ} with hAdef
  have hmeas : ∀ s : Set T, MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => cls ⁻¹' {n}) := fun i j hij =>
    Set.disjoint_left.2 fun τ hi hj => hij (hi.symm.trans hj)
  have hU : A = ⋃ n : ℕ, A ∩ cls ⁻¹' {n} := by
    ext τ; simp
  have hU' : (Set.univ : Set T) = ⋃ n : ℕ, cls ⁻¹' {n} := by
    ext τ; simp
  rw [hU, measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_right
    Set.inter_subset_right) fun n => hmeas _]
  calc ∑' n, Q (A ∩ cls ⁻¹' {n}) ≤ ∑' n, ENNReal.ofReal (C * ρ ^ (m + 1)) * Q (cls ⁻¹' {n}) :=
        ENNReal.tsum_le_tsum fun n => ?_
    _ = ENNReal.ofReal (C * ρ ^ (m + 1)) * Q Set.univ := by
        rw [ENNReal.tsum_mul_left, hU', measure_iUnion hdisj fun n => hmeas _]
    _ = ENNReal.ofReal (C * ρ ^ (m + 1)) := by rw [measure_univ, mul_one]
  by_cases hn : m < n
  · have hset : A ∩ cls ⁻¹' {n} = {τ | cls τ = n ∧ τ ∈ B} := by
      ext τ
      simp only [hAdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hB, -⟩, hc⟩; exact ⟨hc, hB⟩
      · rintro ⟨hc, hB⟩; exact ⟨⟨hB, hc ▸ hn⟩, hc⟩
    rw [hset]
    refine (h n).trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC)
  · have hset : A ∩ cls ⁻¹' {n} = ∅ := Set.eq_empty_of_forall_notMem fun τ hτ => by
      have h1 := hτ.1.2
      have h2 : cls τ = n := hτ.2
      omega
    rw [hset, measure_empty]
    exact bot_le

end ClassInvariantLaw

namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A member `Q` of the family of a probability law `P` scales each class by one density `d`**:
every set inside the class `c` has `Q`-mass `d c` times its `P`-mass. -/
theorem IsMember.measure_eq_density_mul {ι : Type*} {P : Measure T} [IsProbabilityMeasure P]
    {cls : T → ι} {Q : Measure T} (h : ClassInvariantLaw.IsMember P cls Q) :
    ∃ d : ι → ℝ≥0∞, (∀ c, d c ≠ ⊤) ∧
      ∀ (c : ι) (A : Set T), (∀ τ ∈ A, cls τ = c) → Q A = d c * P A := by
  obtain ⟨d, hd, hs, -⟩ := IsMember.exists_density h
  refine ⟨d, hd, fun c A hA => ?_⟩
  rw [← Measure.tsum_indicator_apply_singleton Q A (Set.to_countable A).measurableSet,
    ← Measure.tsum_indicator_apply_singleton P A (Set.to_countable A).measurableSet,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  by_cases hτ : τ ∈ A
  · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, hs τ, hA τ hτ]
  · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero]

/-- **A per-class ratio bound passes from the base to every member**: if
`P(cls = c, B) ≤ r c · P(cls = c)` for every class, the same holds for `Q`. Here `P` is the base, a
probability law, and `Q` the member. -/
theorem IsMember.measure_class_inter_le {ι : Type*} {P : Measure T} [IsProbabilityMeasure P]
    {cls : T → ι} {Q : Measure T} (h : ClassInvariantLaw.IsMember P cls Q) (B : Set T) (r : ι
        → ℝ≥0∞)
    (hP : ∀ c, P {τ | cls τ = c ∧ τ ∈ B} ≤ r c * P {τ | cls τ = c}) (c : ι) :
    Q {τ | cls τ = c ∧ τ ∈ B} ≤ r c * Q {τ | cls τ = c} := by
  obtain ⟨d, -, hd⟩ := IsMember.measure_eq_density_mul h
  rw [hd c _ fun τ hτ => hτ.1, hd c {τ | cls τ = c} fun τ hτ => hτ, mul_left_comm]
  exact mul_le_mul_right (hP c) (d c)

open Filter Topology in
/-- **Truncated size families grow with the truncation level**: a member of the family truncated
at `J'` is a member of the family truncated at any `J ≥ J'`. -/
theorem IsMember.of_truncatedSize_le {T : Type*} [MeasurableSpace T] {P : MeasureTheory.Measure T}
    {sz : T → ℕ} {J' J : ℕ} (hJ : J' ≤ J) {Q : MeasureTheory.Measure T}
    (hQ : ClassInvariantLaw.IsMember P
      (ClassInvariantLaw.truncatedSize sz (↑J' : ℕ∞)) Q) :
    ClassInvariantLaw.IsMember P
    (ClassInvariantLaw.truncatedSize sz (↑J : ℕ∞)) Q := by
  obtain ⟨f, hf, hc, hZ, rfl⟩ := (isMember_truncatedSize_iff P sz J' Q).1 hQ
  exact (isMember_truncatedSize_iff P sz J _).2
    ⟨f, hf, fun n hn => (hc n (hJ.trans hn)).trans (hc J hJ).symm, hZ, rfl⟩

open scoped BigOperators in
/-- **The law with a given class-mass vector that agrees with the base within every class.** For
a probability base `P` that charges every outcome and gives equal mass to any two outcomes of
one class, and a probability law `Q`, some member of the closure of the family of `P` has the
class masses of `Q` and also gives equal mass to any two outcomes of one class. -/
theorem exists_isClosureMember_classMasses {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] (cls : T → ι)
    (hP0 : ∀ (τ : T), (P : Set T → ENNReal) {τ} ≠ (0 : ENNReal))
    (hP : ∀ (τ τ' : T), cls τ = cls τ' → (P : Set T → ENNReal) {τ} = (P : Set T → ENNReal) {τ'})
    (Q : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure Q] : ∃ Q',
    ClassInvariantLaw.IsClosureMember P cls Q' ∧
    (∀ (c : ι), (Q' : Set T → ENNReal) (cls ⁻¹' {c}) = (Q : Set T → ENNReal) (cls ⁻¹' {c})) ∧
    ∀ (τ τ' : T), cls τ = cls τ' → (Q' : Set T → ENNReal) {τ} = (Q' : Set T → ENNReal) {τ'} := by
  set f : ι → ℝ≥0 := fun c => (Q (cls ⁻¹' {c}) / P (cls ⁻¹' {c})).toNNReal with hf
  have hfc : ∀ c, (f c : ℝ≥0∞) * P (cls ⁻¹' {c}) = Q (cls ⁻¹' {c}) := fun c => by
    by_cases h0 : P (cls ⁻¹' {c}) = 0
    · have he : cls ⁻¹' {c} = ∅ := Set.eq_empty_of_forall_notMem fun τ hτ =>
        hP0 τ (measure_mono_null (Set.singleton_subset_iff.2 hτ) h0)
      rw [h0, mul_zero, he, measure_empty]
    · rw [hf, ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) h0),
        ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
  have hZ : ClassInvariantLaw.classNormalizer P cls f = 1 := by
    rw [ClassInvariantLaw.classNormalizer_eq, tsum_congr fun τ => mul_comm _ _,
      ← InformationTheory.tsum_coverSum_mul (fun τ => P {τ}) cls (fun c => (f c : ℝ≥0∞))]
    rw [tsum_congr fun c => (show InformationTheory.coverSum (fun τ => P {τ}) cls c * (f c : ℝ≥0∞) =
        InformationTheory.coverSum (fun τ => Q {τ}) cls c by
      rw [← InformationTheory.measure_preimage_singleton_eq_coverSum,
          ← InformationTheory.measure_preimage_singleton_eq_coverSum,
        mul_comm, hfc])]
    rw [InformationTheory.tsum_coverSum, InformationTheory.tsum_measure_singleton, measure_univ]
  refine ⟨ClassInvariantLaw.factorLaw P cls f,
    ⟨f, by rw [hZ]; exact one_ne_zero, by rw [hZ]; exact ENNReal.one_ne_top, rfl⟩,
    fun c => ?_, fun τ τ' h => ?_⟩
  · rw [ClassInvariantLaw.factorLaw_preimage_singleton, hZ, inv_one, one_mul, hfc]
  · rw [ClassInvariantLaw.factorLaw_singleton, ClassInvariantLaw.factorLaw_singleton, h, hP τ τ' h]

open Filter in
/-- **A member keeps the base's fraction of a set within every size.** If a set `B` takes the
fraction `r` of the base's mass at every size, it takes the fraction `r` at every size under every
member of the size family truncated at any level. Here the base is a probability law. -/
theorem IsMember.measure_size_inter_eq {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {P Q : MeasureTheory.Measure T} [MeasureTheory.IsProbabilityMeasure P]
    {sz : T → ℕ} {J : ℕ∞}
    (h : ClassInvariantLaw.IsMember P
      (ClassInvariantLaw.truncatedSize sz J) Q)
    (B : Set T) (r : ENNReal)
    (hP : ∀ (n : ℕ), (P : Set T → ENNReal) {τ | sz τ = n ∧ τ ∈ B}
      = r * (P : Set T → ENNReal) {τ | sz τ = n})
    (n : ℕ) : (Q : Set T → ENNReal) {τ | sz τ = n ∧ τ ∈ B} = r * (Q : Set T → ENNReal) {τ | sz τ =
    n} := by
  obtain ⟨d, -, hd⟩ := IsMember.measure_eq_density_mul h
  rw [hd (min (n : ℕ∞) J) _ fun τ hτ => by rw [truncatedSize_eq, hτ.1],
    hd (min (n : ℕ∞) J) {τ | sz τ = n} fun τ hτ => by rw [truncatedSize_eq, hτ.out], hP n,
    mul_left_comm]

/-- On a set lying inside one class `c`, the law of a class factor `f` is the base scaled by
`Z_f⁻¹ · f_c`. -/
theorem factorLaw_apply_of_forall_eq {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {ι : Type*} (P : MeasureTheory.Measure T) (cls : T → ι) (f : ι → NNReal) {c : ι}
    {A : Set T} (hA : ∀ τ ∈ A, cls τ = c) : (ClassInvariantLaw.factorLaw
    P cls f : Set T → ENNReal) A = (ClassInvariantLaw.classNormalizer P
    cls f)⁻¹ * ((↑(f c) : ENNReal) * (P : Set T → ENNReal) A) := by
  rw [ClassInvariantLaw.factorLaw, Measure.smul_apply, withDensity_apply _
      MeasurableSet.of_discrete, smul_eq_mul,
    setLIntegral_congr_fun MeasurableSet.of_discrete (g := fun _ => (f c : ℝ≥0∞))
      (fun τ hτ => by rw [hA τ hτ]),
    setLIntegral_const]

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- **Decomposing a sum over outcomes by classes**: `Σ_τ g τ = Σ_c Σ_{τ ∈ c} g τ`, in `ℝ≥0∞`. -/
lemma tsum_eq_tsum_tsum_indicator {ι : Type*} (cls : T → ι) (g : T → ℝ≥0∞) :
    ∑' τ, g τ = ∑' c, ∑' τ, (cls ⁻¹' {c}).indicator g τ := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (cls τ) fun c hc => Set.indicator_of_notMem (fun h => hc h.symm) g,
    Set.indicator_of_mem (show τ ∈ cls ⁻¹' {cls τ} from rfl) g]

/-- **The coincidence mass on a set where two laws are proportional to a base**: if
`Q{τ} = c·P{τ}` and `Q'{τ} = c'·P{τ}` on `A` and `P(A) < ∞`, then
`Σ_{τ ∈ A} Q{τ} Q'{τ} = Q(A)·Q'(A)·(Σ_{τ ∈ A} P{τ}²) / P(A)²` (both sides `0` when `P(A) = 0`). -/
theorem tsum_indicator_mul_eq_of_proportional {P Q Q' : Measure T} {A : Set T} {c c' : ℝ≥0∞}
    (hPA : P A ≠ ⊤) (hQ : ∀ τ ∈ A, Q {τ} = c * P {τ}) (hQ' : ∀ τ ∈ A, Q' {τ} = c' * P {τ}) :
    ∑' τ, A.indicator (fun τ => Q {τ} * Q' {τ}) τ =
      Q A * Q' A * (∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ) / P A ^ 2 := by
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hmass : ∀ (R : Measure T) (d : ℝ≥0∞), (∀ τ ∈ A, R {τ} = d * P {τ}) → R A = d * P A :=
    fun R d hR => by
      rw [← Measure.tsum_indicator_apply_singleton R A hA,
        ← Measure.tsum_indicator_apply_singleton P A hA, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun τ => ?_
      by_cases h : τ ∈ A
      · simp only [Set.indicator_of_mem h, hR τ h]
      · simp only [Set.indicator_of_notMem h, mul_zero]
  have hL : ∑' τ, A.indicator (fun τ => Q {τ} * Q' {τ}) τ =
      c * c' * ∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    by_cases h : τ ∈ A
    · simp only [Set.indicator_of_mem h, hQ τ h, hQ' τ h]
      ring
    · simp only [Set.indicator_of_notMem h, mul_zero]
  rw [hL, hmass Q c hQ, hmass Q' c' hQ']
  by_cases h0 : P A = 0
  · have hS : ∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      by_cases h : τ ∈ A
      · rw [Set.indicator_of_mem h, measure_mono_null (Set.singleton_subset_iff.2 h) h0]
        simp
      · exact Set.indicator_of_notMem h _
    rw [hS, h0]
    simp
  · have hp : P A ^ 2 * (P A ^ 2)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (pow_ne_zero 2 h0) (ENNReal.pow_ne_top hPA)
    rw [div_eq_mul_inv]
    calc c * c' * ∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ
        = c * c' * (∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ) * (P A ^ 2 * (P A ^ 2)⁻¹) := by
          rw [hp, mul_one]
      _ = c * P A * (c' * P A) * (∑' τ, A.indicator (fun τ => P {τ} ^ 2) τ) * (P A ^ 2)⁻¹ := by
          ring

/-! ### Class masses as sums of point masses -/

/-- The class mass is the sum of the point masses of the class. -/
lemma measure_preimage_singleton_eq_tsum {ι : Type*} (P : Measure T) (cls : T → ι) (c : ι) :
    P (cls ⁻¹' {c}) = ∑' τ : {x // cls x = c}, P {(τ : T)} := by
  have h := tsum_measure_preimage_singleton (μ := P) (f := (id : T → T)) (s := cls ⁻¹' {c})
    (Set.to_countable _) fun _ _ => measurableSet_singleton _
  exact h.symm

/-- **Regrouping a sum over outcomes by classes**: `Σ_τ P{τ}·φ(cls τ) = Σ_c P(cls⁻¹{c})·φ c`. -/
lemma tsum_mul_comp_cls {ι : Type*} (P : Measure T) (cls : T → ι) (φ : ι → ℝ≥0∞) :
    ∑' τ, P {τ} * φ (cls τ) = ∑' c, P (cls ⁻¹' {c}) * φ c := by
  rw [← InformationTheory.tsum_coverSum_mul (fun τ => P {τ}) cls φ]
  refine tsum_congr fun c => ?_
  rw [measure_preimage_singleton_eq_tsum, InformationTheory.coverSum]

/-! ### Spreading a member over many sizes -/

/-- **Members spread over many sizes have small point masses.** If infinitely many sizes carry base
mass, then for every `K` some member of the size family has every point mass at most `1/K`: its
factor is `1/p_n` on `K` sizes `n` of positive base mass `p_n` and `1` elsewhere, so it puts mass
`1/Z ≤ 1/K` on each of the `K` sizes. Its factor is constant beyond the largest of them, so it is a
member of the family truncated at every level `J` from some `J₀` on. Here the base is a probability
law. -/
theorem exists_isMember_truncatedSize_measure_singleton_le (P : Measure T)
    [IsProbabilityMeasure P] (sz : T → ℕ) (hunb : {n | P (sz ⁻¹' {n}) ≠ 0}.Infinite) (K : ℕ) :
    ∃ J₀ : ℕ, ∃ Q : Measure T, (∀ J : ℕ, J₀ ≤ J → ClassInvariantLaw.IsMember P (truncatedSize sz J)
        Q) ∧
      ∀ τ, Q {τ} ≤ (K : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨t, ht, htK⟩ := hunb.exists_subset_card_eq K
  have hpt : ∀ n, P (sz ⁻¹' {n}) ≠ ⊤ := fun n => measure_ne_top P _
  have hp0 : ∀ n ∈ t, P (sz ⁻¹' {n}) ≠ 0 := fun n hn => ht hn
  set f : ℕ → ℝ≥0 := fun n => if n ∈ t then ((P (sz ⁻¹' {n})).toNNReal)⁻¹ else 1 with hf
  have hfpos : ∀ n, 0 < f n := by
    intro n
    by_cases hn : n ∈ t
    · simp only [hf, if_pos hn]
      exact inv_pos.2 (ENNReal.toNNReal_pos (hp0 n hn) (hpt n))
    · simp only [hf, if_neg hn]
      exact one_pos
  have hpf_mem : ∀ n ∈ t, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞) = 1 := by
    intro n hn
    simp only [hf, if_pos hn]
    rw [ENNReal.coe_inv (ENNReal.toNNReal_pos (hp0 n hn) (hpt n)).ne',
      ENNReal.coe_toNNReal (hpt n), ENNReal.mul_inv_cancel (hp0 n hn) (hpt n)]
  have hpf_not : ∀ n ∉ t, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞) = P (sz ⁻¹' {n}) := by
    intro n hn
    simp [hf, hn]
  have hZ : ClassInvariantLaw.classNormalizer P sz f = ∑' n, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞) := by
    rw [ClassInvariantLaw.classNormalizer_eq, ← tsum_mul_comp_cls P sz (fun n => (f n
        : ℝ≥0∞))]
    exact tsum_congr fun τ => mul_comm _ _
  have hsum_p : ∑' n, P (sz ⁻¹' {n}) = 1 := by
    have h := tsum_mul_comp_cls P sz (fun _ => (1 : ℝ≥0∞))
    simp only [mul_one] at h
    rw [← h, ProbabilityTheory.Occupancy.tsum_measure_singleton]
  have hZge : (K : ℝ≥0∞) ≤ ClassInvariantLaw.classNormalizer P sz f := by
    rw [hZ]
    calc (K : ℝ≥0∞) = ∑ n ∈ t, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞) := by
          rw [Finset.sum_congr rfl hpf_mem, Finset.sum_const, htK, nsmul_eq_mul, mul_one]
      _ ≤ ∑' n, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞) := ENNReal.sum_le_tsum t
  have hZle : ClassInvariantLaw.classNormalizer P sz f ≤ K + 1 := by
    rw [hZ]
    calc ∑' n, P (sz ⁻¹' {n}) * (f n : ℝ≥0∞)
        ≤ ∑' n, ((t : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) n + P (sz ⁻¹' {n})) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          by_cases hn : n ∈ t
          · rw [hpf_mem n hn, Set.indicator_of_mem (Finset.mem_coe.2 hn)]
            exact le_self_add
          · rw [hpf_not n hn, Set.indicator_of_notMem (by simpa using hn), zero_add]
      _ = K + 1 := by
          rw [ENNReal.tsum_add, hsum_p, ← sum_eq_tsum_indicator, Finset.sum_const, htK,
            nsmul_eq_mul, mul_one]
  have hZt : ClassInvariantLaw.classNormalizer P sz f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top K, ENNReal.one_ne_top⟩) hZle
  refine ⟨t.sup id + 1, ClassInvariantLaw.factorLaw P sz f, fun J hJ => ?_, fun τ => ?_⟩
  · have hnot : ∀ n, J ≤ n → n ∉ t := fun n hn hnt => by
      have := Finset.le_sup (f := id) hnt
      simp only [id] at this
      omega
    refine (isMember_truncatedSize_iff P sz J _).2 ⟨f, hfpos, fun n hn => ?_, hZt, rfl⟩
    simp only [hf, if_neg (hnot n hn), if_neg (hnot J le_rfl)]
  · rw [ClassInvariantLaw.factorLaw_singleton]
    have hone : (f (sz τ) : ℝ≥0∞) * P {τ} ≤ 1 := by
      by_cases hn : sz τ ∈ t
      · have hsub : ({τ} : Set T) ⊆ sz ⁻¹' {sz τ} :=
          Set.singleton_subset_iff.2 (Set.mem_preimage.2 (Set.mem_singleton _))
        calc (f (sz τ) : ℝ≥0∞) * P {τ} ≤ (f (sz τ) : ℝ≥0∞) * P (sz ⁻¹' {sz τ}) := by
              gcongr
          _ = 1 := by rw [mul_comm, hpf_mem _ hn]
      · simp only [hf, if_neg hn, ENNReal.coe_one, one_mul]
        exact prob_le_one
    calc (ClassInvariantLaw.classNormalizer P sz f)⁻¹ * ((f (sz τ) : ℝ≥0∞) * P {τ})
        ≤ (ClassInvariantLaw.classNormalizer P sz f)⁻¹ * 1 := by gcongr
      _ ≤ (K : ℝ≥0∞)⁻¹ := by rw [mul_one]; exact ENNReal.inv_le_inv.2 hZge

end ClassInvariantLaw

end -- fold block
