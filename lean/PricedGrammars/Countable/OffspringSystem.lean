/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.CountVectorLaw
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail

/-!
# The offspring polynomial system of a law on a countable skeleton with finitely many productions at
every rule

On a countable skeleton whose every rule has finitely many productions
(`CountableSkeleton.HasFiniteProductions`), a law `Q` gives a monotone polynomial system `𝔉_Q`: the
productions of `R` are the monomials of the coordinate `R`, the probability `Q(p|R)` (read in `ℝ`)
is the coefficient, and the reference multiplicities `c_p(S)` are the exponents, so `𝔉_Q(y)_R = Σ_p
Q(p|R) Π_S y_S^{c_p(S)}` — the countable form of the finite skeleton's `Skeleton.offspringSystem`,
with which it agrees on a finite skeleton read as a countable one. With finitely many rules, the
offspring measures of `𝔉_Q` are the offspring laws of `Q`, `𝔉_Q` is probabilistic, its mean matrix
is `M_Q` read in `ℝ`, it is the tree system on the cube `[0, 1]^V`, and its iterates from `0` are
the masses of the derivations of bounded height. So every theorem of the library stated on a
monotone polynomial system or on its offspring measures reads at a law on finitely many rules.

## Main definitions

* `CountableSkeleton.ProperLaw.offspringSystem` — the offspring polynomial system `𝔉_Q` of a law
  on a skeleton with finitely many productions at every rule.

## Main results

* `CountableSkeleton.ProperLaw.offspringSystem_toProperLaw` — on a finite skeleton,
  the system of the countable law read from a proper law `Q` is `Skeleton.offspringSystem Q`.
* `CountableSkeleton.ProperLaw.offspringMeasure_offspringSystem` — with finitely many rules, the
  offspring measures of `𝔉_Q` are the offspring laws `ProperLaw.offspringMeasure`.
* `CountableSkeleton.ProperLaw.isProbabilistic_offspringSystem`,
  `CountableSkeleton.ProperLaw.meanMatrix_offspringSystem` — with finitely many rules, `𝔉_Q` is
  probabilistic and its mean matrix is `M_Q` read in `ℝ`.
* `CountableSkeleton.ProperLaw.evalReal_offspringSystem` — on the cube, `𝔉_Q` is the tree system.
* `CountableSkeleton.ProperLaw.iterate_evalReal_offspringSystem_zero` — the `n`-th iterate of
  `𝔉_Q` from `0` is the mass `Q_R(height ≤ n)` of the derivations of height at most `n`.
* `CountableSkeleton.ProperLaw.hessianOne_offspringSystem` — on finitely many rules with finitely
  many productions at every rule, the second derivative at `𝟙` of the rows read as laws is that of
  the offspring system.
* `CountableSkeleton.ProperLaw.offspringMeasure_singleton` — on countably many rules, the offspring
  law of `Q` at `R` gives a finitely supported count vector the mass
  `CountableSkeleton.countVectorLaw` gives it.
* `Skeleton.offspringMeasure_toProperLaw` — on a finite skeleton the offspring laws
  of the countable law read from a proper law `Q` are the offspring measures of
  `Skeleton.offspringSystem`.

## Modeling decisions

* **Finitely many productions at every rule is a hypothesis of the definition**, as the polynomial
  system needs finitely many monomials per coordinate; the finite-type statements carry `[Finite V]`
  or `[Fintype V]`.
* **Read, not formed.** The coefficients are the law's probabilities read in `ℝ`; no row is
  edited.

## Scope

Only the identities with the objects of the multitype layer are proved; the probabilistic
readings of the multitype theorems at `𝔉_Q` (a branching process of the rules) are those of the
multitype layer, and their identification with the generations of a derivation of `Q` is not
stated here.

## Tags

countable skeleton, law, finitely many productions at every rule, monotone polynomial system,
offspring measure, tree system, mean matrix
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The offspring polynomial system of a law** on a skeleton with finitely many productions at
every rule: the productions of `R` are the monomials of `R`, `Q(p|R)` read in `ℝ` the coefficient,
and `c_p(S)` the exponent of `S`. -/
def ProperLaw.offspringSystem (Q : G.ProperLaw) (hG : G.HasFiniteProductions) : MonotonePolySystem V
    where
  Monomial R := G.Production R
  monomialFintype R := @Fintype.ofFinite _ (hG R)
  coeff R p := (Q.rows R p).toReal
  coeff_nonneg _ _ := ENNReal.toReal_nonneg
  exponent R p S := G.mult R p S

/-- **Agreement with the finite skeleton's system**: on a finite skeleton, the
offspring system of the countable law read from a proper law `Q` is `Skeleton.offspringSystem Q`. -/
theorem ProperLaw.offspringSystem_toProperLaw [Fintype V] {H : Skeleton V}
    {Q : H.ProdFun} (hQ : H.IsProperLaw Q) :
    (H.toProperLaw Q hQ).offspringSystem (H.hasFiniteProductions_toCountableSkeleton) =
      H.offspringSystem Q hQ.1 := by
  unfold ProperLaw.offspringSystem Skeleton.offspringSystem
  congr 1
  · exact Subsingleton.elim _ _
  · funext R p
    exact ENNReal.toReal_ofReal (hQ.1 R p)

section Finite

variable [Finite V]

/-- **The offspring measures of the system are the offspring laws of the law.** Here every rule has
finitely many productions. -/
theorem ProperLaw.offspringMeasure_offspringSystem (Q : G.ProperLaw) (hG : G.HasFiniteProductions) :
    (Q.offspringSystem hG).offspringMeasure = Q.offspringMeasure := by
  funext R
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  have hR : Q.offspringMeasure R {x} = ∑' p, Q.rows R p * ({x} : Set (V → ℕ)).indicator 1
      ⇑(G.mult R p) := by
    rw [← Q.lintegral_offspringMeasure R, lintegral_indicator_one (measurableSet_singleton x)]
  rw [hR, MonotonePolySystem.offspringMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  refine tsum_congr fun (p : G.Production R) => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
  have h1 : ENNReal.ofReal (Q.rows R p).toReal = Q.rows R p :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  exact congrArg₂ (· * ·) h1 rfl

/-- **The mean matrix of the system is the mean matrix** read in `ℝ`. Here every rule has finitely
many productions. -/
theorem ProperLaw.meanMatrix_offspringSystem (Q : G.ProperLaw) (hG : G.HasFiniteProductions) :
    (Q.offspringSystem hG).meanMatrix = (G.meanMatrix Q.rows).toMatrix := by
  ext R S
  have h := ((Q.offspringSystem hG).hasMeanMatrix_offspringMeasure).lintegral_eq R S
  rw [Q.offspringMeasure_offspringSystem hG, ← MultitypeGaltonWatson.lmeanMatrix_apply,
    Q.lmeanMatrix_offspringMeasure] at h
  rw [NonnegKernel.toMatrix_apply, h,
    ENNReal.toReal_ofReal ((Q.offspringSystem hG).hasMeanMatrix_offspringMeasure.nonneg R S)]

end Finite

variable [Fintype V]

/-- **The system of a law is probabilistic.** Here every rule has finitely many productions. -/
theorem ProperLaw.isProbabilistic_offspringSystem (Q : G.ProperLaw) (hG : G.HasFiniteProductions) :
    (Q.offspringSystem hG).IsProbabilistic :=
  ((Q.offspringSystem hG).isProbabilityMeasure_offspringMeasure_iff).mp fun R => by
    rw [Q.offspringMeasure_offspringSystem hG]
    infer_instance

/-- **On the cube the system is the tree system**, read in `ℝ`. Here every rule has finitely many
productions. -/
theorem ProperLaw.evalReal_offspringSystem (Q : G.ProperLaw) (hG : G.HasFiniteProductions) {s : V
    → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (R : V) :
    (Q.offspringSystem hG).evalReal s R =
      (G.generatingMap Q.rows (fun S => ENNReal.ofReal (s S)) R).toReal := by
  rw [← MonotonePolySystem.genFun_offspringMeasure, Q.offspringMeasure_offspringSystem hG,
    Q.genFun_offspringMeasure hs R]

/-- **The iterates of the system from `0` are the masses of the derivations of bounded height**:
`(𝔉_Q)^[n](0)_R = Q_R(height ≤ n)`, read in `ℝ`. Here every rule has finitely many productions. -/
theorem ProperLaw.iterate_evalReal_offspringSystem_zero (Q : G.ProperLaw) (hG :
    G.HasFiniteProductions)
    (n : ℕ) :
    (Q.offspringSystem hG).evalReal^[n] 0 = fun R => (G.heightMass Q.rows n R).toReal := by
  have hle : ∀ n R, G.heightMass Q.rows n R ≤ 1 := fun n R => by
    rw [heightMass_eq_iterate]
    calc (G.generatingMap Q.rows)^[n] 0 R ≤ (G.generatingMap Q.rows)^[n] 1 R :=
          (Monotone.iterate (G.generatingMap Q.rows).monotone n) bot_le R
      _ = 1 := by rw [Function.iterate_fixed (generatingMap_one Q)]; rfl
  induction n with
  | zero =>
    funext R
    simp [heightMass_eq_iterate]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext R
    have hs : (fun S => (G.heightMass Q.rows n S).toReal) ∈ Set.Icc (0 : V → ℝ) 1 :=
      ⟨fun S => ENNReal.toReal_nonneg, fun S => by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle n S)⟩
    rw [Q.evalReal_offspringSystem hG hs R]
    simp only [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle n _))]
    rw [heightMass_eq_iterate (n := n + 1), Function.iterate_succ_apply']
    exact congrArg ENNReal.toReal
      (congrFun (congrArg _ (funext fun S => heightMass_eq_iterate Q.rows n S)) R)

end CountableSkeleton

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The second derivative at `𝟙` of the offspring system**: on finitely many rules with finitely
many productions at every rule, the quadratic form `𝔉″_T(𝟙)[x, x]` of the rows read as laws
(`MarkedGaltonWatson.hessianOne`) is that of the offspring polynomial system
(`MonotonePolySystem.hessianOne`). -/
theorem ProperLaw.hessianOne_offspringSystem [Fintype V] (Q : G.ProperLaw) (hG :
    G.HasFiniteProductions)
    (x : V → ℝ) (T : V) :
    MarkedGaltonWatson.hessianOne G.mult Q.productionMeasure x T =
      (Q.offspringSystem hG).hessianOne x T := by
  let : Fintype (G.Production T) := (Q.offspringSystem hG).monomialFintype T
  rw [MarkedGaltonWatson.hessianOne, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [measureReal_def, ProperLaw.productionMeasure_singleton, smul_eq_mul,
    Finsupp.sum_fintype _ _ (fun S => by simp), Finsupp.sum_fintype _ _ (fun S => by simp)]
  rfl

/-- **The offspring law read at a count vector**: on countably many rules, the mass the offspring
law of `Q` at `R` puts on a finitely supported count vector is the count-vector law of the row. -/
theorem ProperLaw.offspringMeasure_singleton {V : Type*} [Countable V] {G : CountableSkeleton V}
    (Q : G.ProperLaw) (R : V) (n : V →₀ ℕ) :
    Q.offspringMeasure R {⇑n} = G.countVectorLaw Q.rows R n := by
  rw [ProperLaw.offspringMeasure, countVectorLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  refine tsum_congr fun p => ?_
  classical
  rw [Set.indicator_apply]
  exact if_congr (by rw [Set.mem_ofPred_eq, eq_comm]; exact DFunLike.coe_injective.eq_iff) rfl rfl

end CountableSkeleton

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The offspring laws through the bridge**: on a finite skeleton, the offspring
laws of the countable law read from a proper law `Q` are the offspring measures of
`Skeleton.offspringSystem Q`. -/
theorem offspringMeasure_toProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    (G.toProperLaw Q hQ).offspringMeasure = (G.offspringSystem Q hQ.1).offspringMeasure := by
  rw [← CountableSkeleton.ProperLaw.offspringSystem_toProperLaw hQ,
    CountableSkeleton.ProperLaw.offspringMeasure_offspringSystem]

end Skeleton

end PricedGrammars
