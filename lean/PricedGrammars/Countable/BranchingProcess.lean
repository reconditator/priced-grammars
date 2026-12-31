/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# The tree system of a law as the generating function of its branching process

A law `Q` on a countable skeleton defines, at every rule `R`, an *offspring law*: the image of the
row `Q(·|R)` under the reference-multiset map `p ↦ c_p`, a probability law on offspring vectors `V →
ℕ`. On finitely many rules this is the offspring law of a multitype Galton–Watson process (the
`MultitypeGaltonWatson` layer). This module proves that the tree system `T_Q` is that process's
offspring generating function on the cube `[0, 1]^V`, that the law's mean matrix is the process's
mean matrix, and that the finishing probabilities `q` are its extinction vector.

## Main definitions

* `CountableSkeleton.ProperLaw.offspringMeasure` — the offspring law at a rule: the image of the
  row under the reference-multiset map.

## Main results

* `CountableSkeleton.ProperLaw.lintegral_offspringMeasure` — on finitely many rules, integrating
  against the offspring law at `R` is averaging over the row: `∫⁻ f dμ_R = Σ_p Q(p|R)·f(c_p)`.
* `CountableSkeleton.ProperLaw.lmeanMatrix_offspringMeasure` — on finitely many rules, the mean
  matrix of the offspring laws is the mean matrix `M_Q`.
* `CountableSkeleton.ProperLaw.genFun_offspringMeasure` — on finitely many rules and for `s` in the
  cube `[0, 1]^V`, the offspring generating function at `s` is the tree system at `s`.
* `CountableSkeleton.ProperLaw.extinctionVector_offspringMeasure` — on finitely many rules, the
  extinction vector of the branching process is the vector `q` of finishing probabilities (read in
  `ℝ`).

## Modeling decisions

* **Read, not formed.** The offspring law is the law's row read through the reference-multiset map;
  no row is edited. Productions with the same reference multiset add their probabilities, as an
  image law does.
* **Rules with any countable number of productions.** A rule may have infinitely many productions;
  only the rule type is finite where the multitype layer is invoked, since that layer is built at
  `[Fintype V]`. The offspring law itself is defined on any rule type.
* **Two carriers.** The tree system acts on `[0, ∞]^V` and the generating function on `ℝ^V`; they
  agree on the cube through `ENNReal.ofReal` and `ENNReal.toReal`, and both vectors of finishing
  probabilities are least fixed points in the cube, which identifies them.

## Scope

* On infinitely many rules the multitype process of the `MultitypeGaltonWatson` layer does not
  exist (it is built on a finite type set, where offspring vectors form a countable set); no
  countable-type branching process, generation sizes or survival events are built here, and the
  finishing probabilities are read through the tree system instead.
* No real mean matrix (`MultitypeGaltonWatson.HasMeanMatrix`) is produced here: the mean matrix may
  have infinite entries when a rule has infinitely many productions.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, chapter II.

## Tags

countable skeleton, law, offspring law, branching process, generating function, finishing
probabilities, extinction vector
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The offspring law of a law at a rule**: the law of the reference multiset `c_p ∈ ℕ^V` of a
production `p` drawn from the row `Q(·|R)`, the image of the row under the reference-multiset
map. -/
def ProperLaw.offspringMeasure (Q : G.ProperLaw) (R : V) : Measure (V → ℕ) :=
  (PMF.map (fun p => ⇑(G.mult R p)) (Q.productionLaw R)).toMeasure

/-- The offspring laws of a law are probability measures. -/
instance ProperLaw.isProbabilityMeasure_offspringMeasure (Q : G.ProperLaw) (R : V) :
    IsProbabilityMeasure (Q.offspringMeasure R) := by
  rw [ProperLaw.offspringMeasure]
  infer_instance

section Finite

variable [Finite V]

/-- **Integrating against the offspring law is averaging over the row**: on finitely many rules,
`∫⁻ f dμ_R = Σ_p Q(p|R)·f(c_p)` for every `f : ℕ^V → [0, ∞]`. -/
theorem ProperLaw.lintegral_offspringMeasure (Q : G.ProperLaw) (R : V) (f : (V → ℕ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂Q.offspringMeasure R = ∑' p, Q.rows R p * f ⇑(G.mult R p) := by
  rw [ProperLaw.offspringMeasure, PMF.lintegral_toMeasure, PMF.expect_def]
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  simp only [ite_mul, zero_mul]
  rw [tsum_eq_single (⇑(G.mult R p)) fun x hx => if_neg hx, if_pos rfl]
  rfl

/-- **The mean matrix of the offspring laws is the mean matrix**: on finitely many rules,
`∫⁻ x(S) dμ_R = M_Q(R, S)`. -/
theorem ProperLaw.lmeanMatrix_offspringMeasure (Q : G.ProperLaw) (R S : V) :
    MultitypeGaltonWatson.lmeanMatrix Q.offspringMeasure R S = G.meanMatrix Q.rows R S := by
  rw [MultitypeGaltonWatson.lmeanMatrix_apply, Q.lintegral_offspringMeasure, meanMatrix_apply]

end Finite

variable [Fintype V]

/-- **The tree system is the offspring generating function**: on finitely many rules and for `s`
in the cube `[0, 1]^V`, `genFun μ s R = T_Q(s)(R)`, the tree system read at `s` in `[0, ∞]` and
back in `ℝ`. -/
theorem ProperLaw.genFun_offspringMeasure (Q : G.ProperLaw) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (R : V) :
    MultitypeGaltonWatson.genFun Q.offspringMeasure s R =
      (G.generatingMap Q.rows (fun S => ENNReal.ofReal (s S)) R).toReal := by
  have hnn : ∀ x : V → ℕ, 0 ≤ ∏ S, s S ^ x S := fun x =>
    Finset.prod_nonneg fun S _ => pow_nonneg (hs.1 S) _
  rw [MultitypeGaltonWatson.genFun, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnn) (Measurable.of_discrete).aestronglyMeasurable,
    Q.lintegral_offspringMeasure, generatingMap_apply]
  congr 1
  refine tsum_congr fun p => congrArg _ ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hs.1 S) _,
    Finsupp.prod_fintype _ _ fun S => pow_zero _]
  exact Finset.prod_congr rfl fun S _ => ENNReal.ofReal_pow (hs.1 S) _

/-- **The finishing probabilities are the extinction vector of the branching process**: on finitely
many rules, `MultitypeGaltonWatson.extinctionVector` of the offspring laws is `q`, read in `ℝ`. -/
theorem ProperLaw.extinctionVector_offspringMeasure (Q : G.ProperLaw) :
    MultitypeGaltonWatson.extinctionVector Q.offspringMeasure =
      fun R => (G.extinctionVector Q.rows R).toReal := by
  set q := G.extinctionVector Q.rows with hq
  have hq1 : ∀ R, q R ≤ 1 := extinctionVector_le_one Q
  have hqtop : ∀ R, q R ≠ ⊤ := extinctionVector_ne_top Q
  have hmem : (fun R => (q R).toReal) ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun R => ENNReal.toReal_nonneg, fun R => by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hq1 R)⟩
  refine le_antisymm ?_ fun R => ?_
  · refine MultitypeGaltonWatson.isLeast_extinctionVector.2 ⟨hmem, funext fun R => ?_⟩
    rw [Q.genFun_offspringMeasure hmem R]
    simp only [ENNReal.ofReal_toReal (hqtop _)]
    rw [generatingMap_extinctionVector]
  · set e := MultitypeGaltonWatson.extinctionVector Q.offspringMeasure with he
    have hemem : e ∈ Set.Icc (0 : V → ℝ) 1 := MultitypeGaltonWatson.extinctionVector_mem_Icc
    have hfix : MultitypeGaltonWatson.genFun Q.offspringMeasure e = e :=
      MultitypeGaltonWatson.genFun_extinctionVector
    have hT : G.generatingMap Q.rows (fun S => ENNReal.ofReal (e S)) ≤
        fun S => ENNReal.ofReal (e S) := fun S => by
      have h := congrFun hfix S
      rw [Q.genFun_offspringMeasure hemem S] at h
      have hle : G.generatingMap Q.rows (fun S => ENNReal.ofReal (e S)) S ≤ 1 :=
        calc G.generatingMap Q.rows (fun S => ENNReal.ofReal (e S)) S
            ≤ G.generatingMap Q.rows 1 S := (G.generatingMap Q.rows).monotone (fun U => by
              simpa using ENNReal.ofReal_le_one.mpr (hemem.2 U)) S
          _ = 1 := congrFun (generatingMap_one Q) S
      refine le_of_eq ?_
      calc G.generatingMap Q.rows (fun S => ENNReal.ofReal (e S)) S
          = ENNReal.ofReal (G.generatingMap Q.rows (fun S => ENNReal.ofReal (e S)) S).toReal :=
            (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)).symm
        _ = ENNReal.ofReal (e S) := by rw [h]
    exact ENNReal.toReal_le_of_le_ofReal (hemem.1 R) (extinctionVector_le_of_generatingMap_le hT R)

end CountableSkeleton

end PricedGrammars

end
