/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The collision mass of laws that agree with a base within every class

A law with a class factor agrees with its base `P` within every class: on the class `c` its point
masses are `P{τ}` times the constant `q_c / p_c` (`q_c`, `p_c` the class masses of the law and of
the base). So the probability `⟨Q, Q'⟩ = Σ_τ Q{τ} Q'{τ}` that independent draws from two such laws
coincide is `Σ_c q_c q'_c · (Σ_{τ ∈ c} P{τ}²) / p_c²`: a function of the class masses of the two
laws and of the base's collision mass within every class. For the classes of derivation size
the within-class collision masses are the base's strata at order two, `S_n(2) = Σ_{|τ|=n} P(τ)²`;
when the sizes from `J` on are merged into one class they add up to the collision probability less
its first `J` strata, `Σ_{n ≥ J} S_n(2) = Y_2(s) − Σ_{n<J} S_n(2)`.

## Main results

* `Occupancy.crossCollisionMass_factorLaw` — the cross collision mass of two laws with
  class factors over the same classes, class by class.
* `Occupancy.crossCollisionMass_factorLaw_truncated` — the same for size factors that
  are constant from a level `J` on: the sizes below `J` one by one, the sizes from `J` on merged.
* `Skeleton.crossCollisionMass_eq_tsum_of_isMember`,
  `Skeleton.crossCollisionMass_eq_sum_range_of_isMember` — for the members of the size
  family of a derivation law (untruncated, and truncated at `J`), the cross collision mass in terms
  of their size masses and the base's strata at orders one and two, with the merged tail
  `Y_2(s) − Σ_{n<J} S_n(2)` (`Skeleton.tsum_strataSum_two_ge`).

## Modeling decisions

* **The general identities live with the family.** Regrouping a sum by classes
  (`ClassInvariantLaw.tsum_eq_tsum_tsum_indicator`) and the coincidence mass on a set where two
  laws are proportional to a base (`ClassInvariantLaw.tsum_indicator_mul_eq_of_proportional`) are
  stated in `PricedGrammars.Classical.InformationTheory.ClassInvariantLaws`; this module
  applies them to the cross collision mass `Occupancy.crossCollisionMass`.
* **Classes of zero base mass contribute zero.** Every mass lives in `ℝ≥0∞`; on a class of zero
  base mass both laws vanish, and the term is `0 · … / 0 = 0`.
* **Laws named by their factors.** The members are the `ClassInvariantLaw.factorLaw`
  laws; nothing here forms a law, and nothing reweights rows.

## Scope

Identities for the coincidence mass of two laws with class factors over a countable set, and their
reading on the size classes of a derivation law. Nothing here bounds the strata, the collision
probability or the class masses of any particular law.

## Tags

collision, class-invariant family, strata, collision probability, size classes
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Occupancy

open ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The cross collision mass of two laws with class factors, class by class**: for a finite base
`P` and factors `f`, `f'` over the same classes,
`⟨Q, Q'⟩ = Σ_c q_c q'_c · (Σ_{τ ∈ c} P{τ}²) / p_c²`, with `Q`, `Q'` the two laws and `q_c`, `q'_c`,
`p_c` the masses that `Q`, `Q'` and `P` give the class `c`. -/
theorem crossCollisionMass_factorLaw {ι : Type*} (P : Measure T) [IsFiniteMeasure P]
    (cls : T → ι) (f f' : ι → ℝ≥0) :
    Occupancy.crossCollisionMass (ClassInvariantLaw.factorLaw P cls f) (ClassInvariantLaw.factorLaw
        P cls f') =
      ∑' c, ClassInvariantLaw.factorLaw P cls f (cls ⁻¹' {c}) * ClassInvariantLaw.factorLaw P cls f'
          (cls ⁻¹' {c}) *
        (∑' τ, (cls ⁻¹' {c}).indicator (fun τ => P {τ} ^ 2) τ) / P (cls ⁻¹' {c}) ^ 2 := by
  rw [Occupancy.crossCollisionMass_eq, tsum_eq_tsum_tsum_indicator cls]
  exact tsum_congr fun c => tsum_indicator_mul_eq_of_proportional (measure_ne_top P _)
    (fun τ hτ => factorLaw_singleton_of_mem P cls f hτ)
    (fun τ hτ => factorLaw_singleton_of_mem P cls f' hτ)

/-- **The cross collision mass of two laws with size factors constant from `J` on**: the sizes below
`J` class by class, and the sizes from `J` on as one class,
`⟨Q, Q'⟩ = Σ_{n<J} q_n q'_n S_n / p_n² + q_{≥J} q'_{≥J} S_{≥J} / p_{≥J}²`, `S` the base's collision
mass within a class, and `q`, `q'`, `p` the masses that the two laws `Q`, `Q'` and the base give it.
Here the base is a finite measure. -/
theorem crossCollisionMass_factorLaw_truncated (P : Measure T) [IsFiniteMeasure P] (sz : T → ℕ)
    (J : ℕ) {f f' : ℕ → ℝ≥0} (hf : ∀ n, J ≤ n → f n = f J) (hf' : ∀ n, J ≤ n → f' n = f' J) :
    Occupancy.crossCollisionMass (ClassInvariantLaw.factorLaw P sz f) (ClassInvariantLaw.factorLaw P
        sz f') =
      ∑ n ∈ Finset.range J, ClassInvariantLaw.factorLaw P sz f (sz ⁻¹' {n})
          * ClassInvariantLaw.factorLaw P sz f' (sz ⁻¹' {n}) *
          (∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ} ^ 2) τ) / P (sz ⁻¹' {n}) ^ 2 +
        ClassInvariantLaw.factorLaw P sz f {τ | J ≤ sz τ} * ClassInvariantLaw.factorLaw P sz f' {τ |
            J ≤ sz τ} *
          (∑' τ, {τ | J ≤ sz τ}.indicator (fun τ => P {τ} ^ 2) τ) / P {τ | J ≤ sz τ} ^ 2 := by
  set g : T → ℝ≥0∞ := fun τ => ClassInvariantLaw.factorLaw P sz f {τ} * ClassInvariantLaw.factorLaw
      P sz f' {τ} with hg
  have hsplit : ∀ τ, g τ =
      ∑ n ∈ Finset.range J, (sz ⁻¹' {n}).indicator g τ + {τ | J ≤ sz τ}.indicator g τ :=
    fun τ => by
      by_cases h : sz τ < J
      · rw [Set.indicator_of_notMem (show τ ∉ {τ | J ≤ sz τ} from not_le.2 h), add_zero,
          Finset.sum_eq_single (sz τ) (fun n _ hn => Set.indicator_of_notMem
            (fun h' => hn h'.symm) g) (fun hn => absurd (Finset.mem_range.2 h) hn),
          Set.indicator_of_mem (show τ ∈ sz ⁻¹' {sz τ} from rfl) g]
      · rw [Set.indicator_of_mem (show τ ∈ {τ | J ≤ sz τ} from not_lt.1 h),
          Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (fun h' => h (by
            rw [Set.mem_preimage, Set.mem_singleton_iff] at h'
            rw [h']
            exact Finset.mem_range.1 hn)) g, zero_add]
  rw [Occupancy.crossCollisionMass_eq, tsum_congr hsplit, ENNReal.tsum_add,
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => tsum_indicator_mul_eq_of_proportional
      (measure_ne_top P _) (fun τ hτ => factorLaw_singleton_of_mem P sz f hτ)
      (fun τ hτ => factorLaw_singleton_of_mem P sz f' hτ)
  · refine tsum_indicator_mul_eq_of_proportional (c := (ClassInvariantLaw.classNormalizer P sz f)⁻¹
        * f J)
      (c' := (ClassInvariantLaw.classNormalizer P sz f')⁻¹ * f' J) (measure_ne_top P _) (fun τ hτ
          => ?_)
      (fun τ hτ => ?_)
    · rw [ClassInvariantLaw.factorLaw_singleton, hf _ hτ, mul_assoc]
    · rw [ClassInvariantLaw.factorLaw_singleton, hf' _ hτ, mul_assoc]

end Occupancy

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The base's collision mass within a size class is the stratum at order two**: for proper
subcritical rows `P` and a law `Pm` equal to their derivation law from `s`,
`Σ_{|τ| = n} Pm{τ}² = S_n(2)`. -/
theorem tsum_indicator_sq_eq_strataSum (G : Skeleton V) (s : V) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (Pm : Measure (G.Derivation s))
    (hPm : Pm = G.derivationMeasure P hPp s) (n : ℕ) :
    ∑' τ, (DerivationLaw.nodeCount ⁻¹' {n}).indicator (fun τ => Pm {τ} ^ 2) τ =
      G.strataSum P s n 2 := by
  rw [strataSum_eq]
  refine tsum_congr fun τ => ?_
  by_cases h : DerivationLaw.nodeCount τ = n
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 h), if_pos h, hPm,
      RootConditioning.derivationMeasure_singleton G hPp hPsub, ENNReal.rpow_two]
  · rw [Set.indicator_of_notMem (show τ ∉ DerivationLaw.nodeCount ⁻¹' {n} from h), if_neg h]

/-- **The strata at order two from `J` on are the collision probability less the first `J` strata**:
`Σ_{n ≥ J} S_n(2) = Y_2(s) − Σ_{n<J} S_n(2)`, for proper subcritical rows. -/
theorem tsum_strataSum_two_ge (G : Skeleton V) (s : V) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (J : ℕ) :
    (∑' n : ℕ, if J ≤ n then G.strataSum P s n 2 else 0) =
      G.collisionProbability P s - ∑ n ∈ Finset.range J, G.strataSum P s n 2 := by
  have hprob := isProbabilityMeasure_derivationMeasure hPp hPsub s
  have hfin : ∀ n, G.strataSum P s n 2 ≠ ⊤ := fun n => by
    rw [← tsum_indicator_sq_eq_strataSum G s hPp hPsub _ rfl n]
    refine ne_top_of_le_ne_top (measure_ne_top (G.derivationMeasure P hPp s)
      (DerivationLaw.nodeCount ⁻¹' {n})) ?_
    rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases h : τ ∈ DerivationLaw.nodeCount ⁻¹' {n}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, pow_two]
      exact mul_le_of_le_one_left' prob_le_one
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hsum : ∑ n ∈ Finset.range J, G.strataSum P s n 2 ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun n _ => hfin n
  have hsplit : G.collisionProbability P s = ∑ n ∈ Finset.range J, G.strataSum P s n 2 +
      ∑' n : ℕ, if J ≤ n then G.strataSum P s n 2 else 0 := by
    rw [CensusPressure.collisionProbability_eq_tsum_strataSum]
    have h1 : ∑ n ∈ Finset.range J, G.strataSum P s n 2 =
        ∑' n : ℕ, if n < J then G.strataSum P s n 2 else 0 := by
      rw [tsum_eq_sum (s := Finset.range J) fun n hn => if_neg (fun h => hn
        (Finset.mem_range.2 h))]
      exact Finset.sum_congr rfl fun n hn => (if_pos (Finset.mem_range.1 hn)).symm
    rw [h1, ← ENNReal.tsum_add]
    refine tsum_congr fun n => ?_
    by_cases h : n < J
    · rw [if_pos h, if_neg (not_le.2 h), add_zero]
    · rw [if_neg h, if_pos (not_lt.1 h), zero_add]
  rw [hsplit, ENNReal.add_sub_cancel_left hsum]

/-- **The base's collision mass on the sizes from `J` on**: `Σ_{|τ| ≥ J} Pm{τ}² = Y_2(s) − Σ_{n<J}
S_n(2)`. Here `P` is proper and subcritical and `Pm` is its derivation law from `s`. -/
theorem tsum_indicator_sq_ge_eq (G : Skeleton V) (s : V) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (Pm : Measure (G.Derivation s))
    (hPm : Pm = G.derivationMeasure P hPp s) (J : ℕ) :
    ∑' τ, {τ | J ≤ DerivationLaw.nodeCount τ}.indicator (fun τ => Pm {τ} ^ 2) τ =
      G.collisionProbability P s - ∑ n ∈ Finset.range J, G.strataSum P s n 2 := by
  rw [← tsum_strataSum_two_ge G s hPp hPsub J,
    ClassInvariantLaw.tsum_eq_tsum_tsum_indicator DerivationLaw.nodeCount]
  refine tsum_congr fun n => ?_
  by_cases hn : J ≤ n
  · rw [if_pos hn, ← tsum_indicator_sq_eq_strataSum G s hPp hPsub Pm hPm n]
    refine tsum_congr fun τ => ?_
    by_cases h : τ ∈ DerivationLaw.nodeCount ⁻¹' {n}
    · have h' : τ ∈ {τ | J ≤ DerivationLaw.nodeCount τ} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at h
        exact show J ≤ DerivationLaw.nodeCount τ from h ▸ hn
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h']
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  · rw [if_neg hn]
    refine ENNReal.tsum_eq_zero.2 fun τ => ?_
    by_cases h : τ ∈ DerivationLaw.nodeCount ⁻¹' {n}
    · have h' : τ ∉ {τ | J ≤ DerivationLaw.nodeCount τ} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at h
        exact show ¬ J ≤ DerivationLaw.nodeCount τ from h ▸ hn
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem h']
    · rw [Set.indicator_of_notMem h]

/-- **The collision mass of two members of the size family of a derivation law.** Let `Pm` be the
derivation law from `s` of proper subcritical rows `P`. For two members `Q`, `Q'` of the size
family of `Pm` (laws agreeing with `Pm` within every size class),
`⟨Q, Q'⟩ = Σ_n q_n q'_n S_n(2) / p_n²`, with `q_n`, `p_n` the laws' masses of size `n` and
`S_n(2) = Σ_{|τ|=n} P(τ)²`, in `[0, ∞]`. -/
theorem crossCollisionMass_eq_tsum_of_isMember (G : Skeleton V) (s : V) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    {Q Q' : Measure (G.Derivation s)}
    (hQ : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q)
    (hQ' : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q') :
    Occupancy.crossCollisionMass Q Q' =
      ∑' n : ℕ, Q (DerivationLaw.nodeCount ⁻¹' {n}) *
        Q' (DerivationLaw.nodeCount ⁻¹' {n}) * G.strataSum P s n 2 /
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ^ 2 := by
  obtain ⟨f, -, -, rfl⟩ := (ClassInvariantLaw.isMember_truncatedSize_top_iff _ _ _).1 hQ
  obtain ⟨f', -, -, rfl⟩ := (ClassInvariantLaw.isMember_truncatedSize_top_iff _ _ _).1 hQ'
  rw [Occupancy.crossCollisionMass_factorLaw]
  refine tsum_congr fun n => ?_
  rw [tsum_indicator_sq_eq_strataSum G s hPp hPsub _ hPm n]

/-- **The collision mass of two members of the size family truncated at `J`.** With `Pm` the
derivation law from `s` of proper subcritical rows `P` and `Q`, `Q'` two members of the family
truncated at `J` (the sizes from `J` on merged into one class),
`⟨Q, Q'⟩ = Σ_{n<J} q_n q'_n S_n(2) / p_n² + q_{≥J} q'_{≥J} (Y_2(s) − Σ_{n<J} S_n(2)) / p_{≥J}²`,
with `q`, `q'`, `p` the masses that `Q`, `Q'` and `Pm` give a size class, `S_n(2) = Σ_{|τ|=n} P(τ)²`
and `Y_2(s)` the collision probability; in `[0, ∞]`. -/
theorem crossCollisionMass_eq_sum_range_of_isMember (G : Skeleton V) (s : V)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) (J : ℕ)
    {Q Q' : Measure (G.Derivation s)}
    (hQ : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q)
    (hQ' : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q') :
    Occupancy.crossCollisionMass Q Q' =
      ∑ n ∈ Finset.range J, Q (DerivationLaw.nodeCount ⁻¹' {n}) *
          Q' (DerivationLaw.nodeCount ⁻¹' {n}) * G.strataSum P s n 2 /
            (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ^ 2 +
        Q {τ | J ≤ DerivationLaw.nodeCount τ} *
          Q' {τ | J ≤ DerivationLaw.nodeCount τ} *
          (G.collisionProbability P s - ∑ n ∈ Finset.range J, G.strataSum P s n 2) /
            (Pm : Measure (G.Derivation s)) {τ | J ≤ DerivationLaw.nodeCount τ} ^ 2 := by
  obtain ⟨f, -, hf, -, rfl⟩ := (ClassInvariantLaw.isMember_truncatedSize_iff _ _ _ _).1 hQ
  obtain ⟨f', -, hf', -, rfl⟩ :=
    (ClassInvariantLaw.isMember_truncatedSize_iff _ _ _ _).1 hQ'
  rw [Occupancy.crossCollisionMass_factorLaw_truncated _ _ J hf hf',
    tsum_indicator_sq_ge_eq G s hPp hPsub _ hPm J]
  refine congrArg (· + _) (Finset.sum_congr rfl fun n _ => ?_)
  rw [tsum_indicator_sq_eq_strataSum G s hPp hPsub _ hPm n]

end Skeleton

end PricedGrammars
