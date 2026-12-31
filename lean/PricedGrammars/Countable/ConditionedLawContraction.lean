/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ConditionedJacobian
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LumpedQuotient
import PricedGrammars.Countable.ThresholdSurvival

/-!
# The conditioned law on countable skeletons: the Jacobian identity, the superharmonic vector, the
contraction

A law `Q` on a countable skeleton with finishing probabilities `q` is read through the derivations
that finish by its conditioned rows `Q_fin(p|R) = Q(p|R) Π_S q(S) ^ c_p(S) / q(R)`
(`CountableSkeleton.extinctionDualRows`; the law `ProperLaw.conditionedLaw` where `q > 0`). This
module bridges the general results of
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/ConditionedJacobian.lean` to the
skeleton: the mean matrix of the conditioned rows is the tree system's Jacobian at `q` conjugated by
`q`; `𝟙 − q` is superharmonic for that Jacobian and `(𝟙 − q)/q` for the conditioned mean matrix;
under boundedly many references per production, a bounded Perron vector with eigenvalue above one, a
finishing floor and a Doeblin condition the conditioned mean matrix decays geometrically in the sup
norm and the conditioned law has expected size bounded uniformly; at finitely many rules an
irreducible law that does not finish and has `q > 0` at every rule has a conditioned law of finite
expected size, and so has, at any number of rules, a law that does not finish, has `q > 0` at every
rule and is lumpable onto finitely many classes with irreducible class mean matrix.

## Main results

* `CountableSkeleton.meanMatrix_extinctionDualRows_apply` — for any row function,
  `M_{Q_fin}(R, S) = (q S / q R) · J_q(R, S)` with `J_q = MultitypeGaltonWatson.markJacobian`
  the tree system's Jacobian at `q`; no hypothesis.
* `CountableSkeleton.markJacobian_smul_one_sub_extinctionVector_le`,
  `CountableSkeleton.meanMatrix_extinctionDualRows_smul_le` — every law: `J_q (𝟙 − q) ≤ 𝟙 − q`, and
  `(𝟙 − q)/q` is superharmonic for `M_{Q_fin}`.
* `CountableSkeleton.localRate_extinctionDualRows_le_one` — every law, at a rule with
  `0 < q R < 1`: the local rate of the conditioned rows is at most one.
* `CountableSkeleton.ProperLaw.isPositiveLaw_conditionedLaw` — the conditioned law of a strictly
  positive law is strictly positive.
* `CountableSkeleton.extinctionVector_pos_of_hasFinishingFloor`,
  `CountableSkeleton.extinctionVector_ne_zero_of_hasFinishingFloor` — a finishing floor makes `q`
  positive at every rule (the floor on `q` itself is
  `CountableSkeleton.HasFinishingFloor.exists_le_extinctionVector`).
* `CountableSkeleton.exists_le_extinctionVector_and_add_le_one` — boundedly many references per
  production, a bounded Perron vector with eigenvalue above one and a finishing floor: `a ≤ q` and
  `q + a ≤ 1` for some `a > 0`.
* `CountableSkeleton.extinctionVector_lt_one_of_isIrreducible` — an irreducible mean matrix and a
  law that does not finish: `q < 1` at every rule.
* `CountableSkeleton.exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le`,
  `CountableSkeleton.exists_expectedSize_extinctionDualRows_le`,
  `CountableSkeleton.hasFiniteExpectedSize_extinctionDualRows` — boundedly many references per
  production, a bounded Perron vector with eigenvalue above one, a finishing floor and a Doeblin
  condition (class D without irreducibility): `‖M_{Q_fin} ^ m‖_∞ ≤ C r ^ m` (`C < ∞`, `r < 1`),
  expected size of the conditioned rows at most one finite `B` at every rule.
* `CountableSkeleton.exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le_of_finite`,
  `CountableSkeleton.hasFiniteExpectedSize_extinctionDualRows_of_finite` — finitely many rules
  (countably many productions, unboundedly many references per production allowed), an irreducible
  mean matrix, a law that does not finish, `q > 0` at every rule: the same decay, and finite
  expected size.
* `CountableSkeleton.hasFiniteExpectedSize_extinctionDualRows_of_isLumpable` — a law lumpable
  along a surjective map onto finitely many classes, with irreducible class mean matrix, `q > 0`
  at every rule, not finishing: the conditioned rows have finite expected size.
* `CountableSkeleton.boundedCollatzWielandt_extinctionDualRows_le_one_of_add_le` — at a rule with
  `q R > 0` when `q + a ≤ 1` everywhere (`a > 0`): `ρ_1c ≤ 1` for the conditioned rows, with no
  bound on the number of references per production.

## Modeling decisions

* The conditioned rows are read from the law and its finishing probabilities; nothing here forms or
  installs a law. Where `q > 0` they are the rows of the law `ProperLaw.conditionedLaw`, and
  `CountableSkeleton.derivMass_extinctionDualRows` reads its derivation masses as `Q(τ)/q(R)`.
* The Jacobian is `MultitypeGaltonWatson.markJacobian Q G.mult q`, the term-by-term partial
  derivative of the tree system (`CountableSkeleton.generatingMap`, equal by `rfl` to the
  marked generating map).
* The class-D hypotheses are passed in the shapes of `CountableSkeleton.IsClassD`
  (`HasBoundedRefs`, a bounded Perron vector, `HasFinishingFloor`, a Doeblin triple); the
  eigenvalue above one is asked of the given bounded Perron vector.
* Finite expected size is `CountableSkeleton.HasFiniteExpectedSize`; a safe law is a strictly
  positive one of finite expected size, so safety of the conditioned law is
  `ProperLaw.isPositiveLaw_conditionedLaw` together with the finite-size results.

## Scope

* The contraction under the class-D bounds uses boundedly many references per production, the
  bounded Perron vector with eigenvalue above one, the finishing floor and the Doeblin condition;
  irreducibility of the mean matrix is not used. A form with a bounded second moment in place of
  boundedly many references per production is not proved.
* At finitely many rules the irreducibility of the mean matrix and `q > 0` are used; the reducible
  case is not covered.
* `ρ_1c ≤ 1` for the conditioned rows is proved here with `q` bounded away from one, at a rule with
  `q > 0`, and under boundedly many references per production in another module
  (`CountableSkeleton.boundedCollatzWielandt_extinctionDualRows_le_one_of_refsBoundedBy`); without
  either it is not claimed.
* Nothing is stated about events of the random tree.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §I.12 and §V.

## Tags

conditioned law, conditioning on finishing, Harris dual, Jacobian, superharmonic vector, Doeblin
condition, finite expected size, lumping
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MultitypeGaltonWatson

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The Jacobian identity and the superharmonic vector -/

/-- The conditioned rows are the rows conditioned by the tree total. -/
theorem extinctionDualRows_eq_markDualRows (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.extinctionDualRows Q = markDualRows Q G.mult (G.extinctionVector Q) := rfl

/-- **The mean matrix of the conditioned rows is the tree system's Jacobian at the tree
total, conjugated by it**: for any row function `Q` with tree total `q`, at every pair of
rules, `M_{Q_fin}(R, S) = (q S / q R) · ∂_S T_{Q,R}(q)`, in `[0, ∞]`. -/
theorem meanMatrix_extinctionDualRows_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    G.meanMatrix (G.extinctionDualRows Q) R S =
      G.extinctionVector Q S / G.extinctionVector Q R *
        markJacobian Q G.mult (G.extinctionVector Q) R S :=
  markMeanKernel_markDualRows_apply _ R S

/-- **The superharmonic vector, division-free**: for every law, the Jacobian of the tree system at
the finishing probabilities `q` does not increase `𝟙 − q`. -/
theorem markJacobian_smul_one_sub_extinctionVector_le (Q : G.ProperLaw) :
    markJacobian Q.rows G.mult (G.extinctionVector Q.rows) • (1 - G.extinctionVector Q.rows) ≤
      1 - G.extinctionVector Q.rows :=
  markJacobian_smul_one_sub_le (fun R => (Q.tsum_rows R).le) (extinctionVector_le_one Q)
    (generatingMap_extinctionVector Q.rows)

/-- **The superharmonic vector of the conditioned rows**: for every law, `(𝟙 − q)/q` is
superharmonic for the mean matrix of the conditioned rows (its value `⊤` at a rule with `q = 0`
makes the inequality trivial there). -/
theorem meanMatrix_extinctionDualRows_smul_le (Q : G.ProperLaw) :
    G.meanMatrix (G.extinctionDualRows Q.rows) •
        (fun R => (1 - G.extinctionVector Q.rows R) / G.extinctionVector Q.rows R) ≤
      fun R => (1 - G.extinctionVector Q.rows R) / G.extinctionVector Q.rows R :=
  markMeanKernel_markDualRows_smul_le (fun R => (Q.tsum_rows R).le) (extinctionVector_le_one Q)
    (generatingMap_extinctionVector Q.rows)

/-- **The conditioned rows have local rate at most one where the law may fail to finish**: for
every law, at a rule with `0 < q R < 1`. -/
theorem localRate_extinctionDualRows_le_one (Q : G.ProperLaw) {R : V}
    (h0 : G.extinctionVector Q.rows R ≠ 0) (h1 : G.extinctionVector Q.rows R < 1) :
    G.localRate (G.extinctionDualRows Q.rows) R ≤ 1 := by
  refine NonnegKernel.convergenceNorm_le_one_of_isExcessive
    (meanMatrix_extinctionDualRows_smul_le Q) ?_ ?_
  · exact (ENNReal.div_pos (tsub_pos_of_lt h1).ne' (extinctionVector_ne_top Q R)).ne'
  · exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h0

/-- **With the finishing probabilities bounded away from one the conditioned law has bounded
Collatz–Wielandt number at most one**: for a law with `q R + a ≤ 1` at every rule (`a > 0`), at
every rule with `q R > 0`. -/
theorem boundedCollatzWielandt_extinctionDualRows_le_one_of_add_le (Q : G.ProperLaw)
    {a : ℝ≥0∞} (ha : a ≠ 0) (hup : ∀ R, G.extinctionVector Q.rows R + a ≤ 1) {R : V}
    (h0 : G.extinctionVector Q.rows R ≠ 0) :
    G.boundedCollatzWielandt (G.extinctionDualRows Q.rows) R ≤ 1 := by
  refine NonnegKernel.boundedCollatzWielandt_le_one_of_isExcessive
    (meanMatrix_extinctionDualRows_smul_le Q) ha (fun S => ?_)
    (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h0)
  have hq1 : G.extinctionVector Q.rows S ≤ 1 := extinctionVector_le_one Q S
  calc a ≤ 1 - G.extinctionVector Q.rows S :=
        ENNReal.le_sub_of_add_le_left (extinctionVector_ne_top Q S) (hup S)
    _ = (1 - G.extinctionVector Q.rows S) / 1 := (div_one _).symm
    _ ≤ (1 - G.extinctionVector Q.rows S) / G.extinctionVector Q.rows S :=
        ENNReal.div_le_div_left hq1 _

/-- The conditioned law of a strictly positive law is strictly positive. Here the finishing
probabilities are positive at every rule. -/
theorem ProperLaw.isPositiveLaw_conditionedLaw {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) : IsPositiveLaw (Q.conditionedLaw hq) := by
  intro R p
  change 0 < G.extinctionDualRows Q.rows R p
  rw [extinctionDualRows_apply]
  refine ENNReal.div_pos (mul_ne_zero (hpos R p).ne' ?_) (extinctionVector_ne_top Q R)
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  exact fun S _ => pow_ne_zero _ (hq S).ne'

/-! ### Bounds on the tree total -/

/-- Under a finishing floor the tree total is positive at every rule, so the
conditioned law `ProperLaw.conditionedLaw` is defined. -/
theorem extinctionVector_pos_of_hasFinishingFloor {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.HasFinishingFloor Q) (R : V) : 0 < G.extinctionVector Q R := by
  obtain ⟨a, ha, hle⟩ := h.exists_le_extinctionVector
  exact lt_of_lt_of_le ha (hle R)

/-- Under a finishing floor the tree total vanishes at no rule: the hypothesis under which
`CountableSkeleton.derivMass_extinctionDualRows` reads the conditioned derivation masses. -/
theorem extinctionVector_ne_zero_of_hasFinishingFloor {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.HasFinishingFloor Q) (R : V) : G.extinctionVector Q R ≠ 0 :=
  (extinctionVector_pos_of_hasFinishingFloor h R).ne'

/-- **The finishing probabilities bounded away from zero and from one**: with boundedly many
references per production, a bounded Perron vector of the mean matrix with eigenvalue above one and
a finishing floor, some `a > 0` has `a ≤ q R` and `q R + a ≤ 1` at every rule. -/
theorem exists_le_extinctionVector_and_add_le_one (hbb : G.HasBoundedRefs) (Q : G.ProperLaw)
    (v : (G.meanMatrix Q.rows).BoundedPerronVector) (hv : 1 < v.radius)
    (hT3 : G.HasFinishingFloor Q.rows) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ R, a ≤ G.extinctionVector Q.rows R ∧
      G.extinctionVector Q.rows R + a ≤ 1 := by
  obtain ⟨bd, hbd⟩ := hbb
  obtain ⟨a₀, ha₀, hlow⟩ := hT3.exists_le_extinctionVector
  obtain ⟨B, hB⟩ := v.upper
  obtain ⟨av, hav, hlowv⟩ := v.lower
  have hu : ⨆ S, v.vec S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hB)
  obtain ⟨δ, hδ, hqle⟩ := exists_extinctionVector_le_one_sub_smul hbd Q hu hv
    (le_of_eq (by rw [v.eq]))
  refine ⟨min a₀ ((δ : ℝ≥0∞) * av), (lt_min ha₀
    (ENNReal.mul_pos (by exact_mod_cast hδ.ne') (by exact_mod_cast hav.ne'))).ne',
    fun R => ⟨(min_le_left _ _).trans (hlow R), ?_⟩⟩
  have h2 : G.extinctionVector Q.rows R ≤ 1 - (δ : ℝ≥0∞) * v.vec R := hqle R
  have h1 : (δ : ℝ≥0∞) * v.vec R ≤ 1 := by
    by_contra h1
    rw [not_le] at h1
    have : G.extinctionVector Q.rows R = 0 := le_antisymm (h2.trans (tsub_eq_zero_of_le h1.le).le)
      bot_le
    exact ha₀.ne' (le_antisymm ((hlow R).trans this.le) bot_le)
  calc G.extinctionVector Q.rows R + min a₀ ((δ : ℝ≥0∞) * av)
      ≤ (1 - (δ : ℝ≥0∞) * v.vec R) + (δ : ℝ≥0∞) * v.vec R :=
        add_le_add h2 ((min_le_right _ _).trans (mul_le_mul' le_rfl (hlowv R)))
    _ = 1 := tsub_add_cancel_of_le h1

/-- **No rule finishes with probability one**: for a law whose mean matrix is irreducible and which
does not finish, `q R < 1` at every rule. No finiteness, positivity or productivity is used. -/
theorem extinctionVector_lt_one_of_isIrreducible (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hfin : ¬ G.IsFinishing Q.rows) (R : V) :
    G.extinctionVector Q.rows R < 1 := by
  have hq1 := extinctionVector_le_one Q
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, G.extinctionVector Q.rows R₀ < 1 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    exact hfin (funext fun S => le_antisymm (hq1 S) (h S))
  have step : ∀ S T, G.meanMatrix Q.rows S T ≠ 0 → G.extinctionVector Q.rows T < 1 →
      G.extinctionVector Q.rows S < 1 := by
    intro S T hST hT
    refine lt_of_le_of_ne (hq1 S) fun hS => hT.ne ?_
    rw [meanMatrix_apply] at hST
    obtain ⟨p, hp⟩ : ∃ p, Q.rows S p * G.mult S p T ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hST (ENNReal.tsum_eq_zero.mpr h)
    refine eq_one_of_mem_support_of_generatingMap_eq Q hq1 (generatingMap_extinctionVector _) hS
      (left_ne_zero_of_mul hp) ?_
    rw [Finsupp.mem_support_iff]
    exact_mod_cast right_ne_zero_of_mul hp
  have key : ∀ T, Relation.TransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R T →
      G.extinctionVector Q.rows T < 1 → G.extinctionVector Q.rows R < 1 := by
    intro T h
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact fun hT => ih (step _ _ h hT)
  exact key R₀ (hirr R R₀) hR₀

/-! ### The contraction under a Doeblin condition -/

/-- **The conditioned law contracts in the sup norm** (the class-D bounds without irreducibility):
for a law with boundedly many references per production, a bounded Perron vector of the mean matrix
with eigenvalue above one, a finishing floor and a Doeblin condition, the powers of the mean matrix
of the conditioned rows decay geometrically: `‖M_{Q_fin} ^ m‖_∞ ≤ C r ^ m` with `C < ∞`, `r < 1`. -/
theorem exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le (hbb : G.HasBoundedRefs)
    (Q : G.ProperLaw) (v : (G.meanMatrix Q.rows).BoundedPerronVector) (hv : 1 < v.radius)
    (hT3 : G.HasFinishingFloor Q.rows)
    (hDn : ∃ (n : ℕ) (κ : ℝ≥0∞) (𝔡 : PMF V), (G.meanMatrix Q.rows).IsDoeblin n κ 𝔡) :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ m,
      NonnegKernel.linftyNorm (G.meanMatrix (G.extinctionDualRows Q.rows) ^ m) ≤ C * r ^ m := by
  obtain ⟨bd, hbd⟩ := hbb
  obtain ⟨a, ha, hlow⟩ := hT3.exists_le_extinctionVector
  obtain ⟨n, κ, 𝔡, hD⟩ := hDn
  exact exists_linftyNorm_pow_markMeanKernel_markDualRows_lfp_le (w := Q.rows) (c := G.mult)
    (fun R => (Q.tsum_rows R).le) (fun R p => hbd R p) v hv ha.ne' hlow hD

/-- **The conditioned law has expected size bounded uniformly**: for a law with boundedly many
references per production, a bounded Perron vector of the mean matrix with eigenvalue above one, a
finishing floor and a Doeblin condition, some `B < ∞` bounds the expected size of the conditioned
rows at every rule. -/
theorem exists_expectedSize_extinctionDualRows_le (hbb : G.HasBoundedRefs) (Q : G.ProperLaw)
    (v : (G.meanMatrix Q.rows).BoundedPerronVector) (hv : 1 < v.radius)
    (hT3 : G.HasFinishingFloor Q.rows)
    (hDn : ∃ (n : ℕ) (κ : ℝ≥0∞) (𝔡 : PMF V), (G.meanMatrix Q.rows).IsDoeblin n κ 𝔡) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ R, G.expectedSize (G.extinctionDualRows Q.rows) R ≤ B := by
  obtain ⟨C, r, hC, hr, h⟩ := exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le hbb Q v hv
    hT3 hDn
  exact ⟨C * (1 - r)⁻¹, ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'),
    fun R => NonnegKernel.potential_one_le_of_linftyNorm_pow_le h R⟩

/-- **The conditioned law is of finite expected size**: for a law with boundedly many references per
production, a bounded Perron vector of the mean matrix with eigenvalue above one, a finishing floor
and a Doeblin condition. -/
theorem hasFiniteExpectedSize_extinctionDualRows (hbb : G.HasBoundedRefs) (Q : G.ProperLaw)
    (v : (G.meanMatrix Q.rows).BoundedPerronVector) (hv : 1 < v.radius)
    (hT3 : G.HasFinishingFloor Q.rows)
    (hDn : ∃ (n : ℕ) (κ : ℝ≥0∞) (𝔡 : PMF V), (G.meanMatrix Q.rows).IsDoeblin n κ 𝔡) :
    G.HasFiniteExpectedSize (G.extinctionDualRows Q.rows) := fun R => by
  obtain ⟨B, hB, h⟩ := exists_expectedSize_extinctionDualRows_le hbb Q v hv hT3 hDn
  exact ne_top_of_le_ne_top hB (h R)

/-! ### Finitely many rules -/

/-- **The conditioned law contracts at finitely many rules**: on a skeleton with finitely many
rules (any countable number of productions, unboundedly many references per production allowed), for
a law with an irreducible mean matrix that does not finish and finishing probabilities positive at
every rule, the powers of the mean matrix of the conditioned rows decay geometrically in the sup
norm. -/
theorem exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le_of_finite [Finite V]
    (Q : G.ProperLaw) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hfin : ¬ G.IsFinishing Q.rows) :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ m,
      NonnegKernel.linftyNorm (G.meanMatrix (G.extinctionDualRows Q.rows) ^ m) ≤ C * r ^ m := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, 0, ENNReal.one_ne_top, zero_lt_one, fun m => by
      simp [NonnegKernel.linftyNorm]⟩
  have := Fintype.ofFinite V
  set q := G.extinctionVector Q.rows with hqdef
  set J := markJacobian Q.rows G.mult q with hJ
  set g := (1 - q) - J • (1 - q) with hg
  have hq1 : ∀ R, q R < 1 := extinctionVector_lt_one_of_isIrreducible Q hirr hfin
  have hfix : markGenFun Q.rows G.mult q = q := generatingMap_extinctionVector Q.rows
  obtain ⟨R₁, hR₁⟩ := Finite.exists_min (fun R => min (q R) (1 - q R))
  have ha : min (q R₁) (1 - q R₁) ≠ 0 := (lt_min (hq R₁) (tsub_pos_of_lt (hq1 R₁))).ne'
  have hlow : ∀ R, min (q R₁) (1 - q R₁) ≤ q R := fun R => (hR₁ R).trans (min_le_left _ _)
  have hup : ∀ R, q R + min (q R₁) (1 - q R₁) ≤ 1 := fun R =>
    (add_le_add le_rfl ((hR₁ R).trans (min_le_right _ _))).trans
      (add_tsub_cancel_of_le (hq1 R).le).le
  have hJne : ∀ a b, G.meanMatrix Q.rows a b ≠ 0 → J a b ≠ 0 := by
    intro a b hab
    rw [meanMatrix_apply] at hab
    obtain ⟨p, hp⟩ : ∃ p, Q.rows a p * G.mult a p b ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hab (ENNReal.tsum_eq_zero.mpr h)
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum p))
    refine pos_iff_ne_zero.mpr (mul_ne_zero (left_ne_zero_of_mul hp)
      (mul_ne_zero (right_ne_zero_of_mul hp) ?_))
    rw [Finsupp.prod, Finset.prod_ne_zero_iff]
    exact fun S _ => pow_ne_zero _ (hq S).ne'
  have hJirr : J.IsIrreducible := fun R S =>
    Relation.TransGen.mono (fun a b hab => hJne a b hab) R S (hirr R S)
  obtain ⟨S₀, hS₀⟩ : ∃ S, g S ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hfin
    rw [isFinishing_iff_forall_localRate_le_one_of_pos Q hq]
    intro R
    have hM1 : G.meanMatrix Q.rows • (1 : V → ℝ≥0∞) ≤ 1 := fun S => by
      have h0 := h S
      rw [hg, Pi.sub_apply, tsub_eq_zero_iff_le] at h0
      exact markMeanKernel_smul_one_le_one_of_le_markJacobian_smul
        (fun R => (Q.tsum_rows R).le) hfix (fun R => (hq R).ne') hq1 h0
    change (G.meanMatrix Q.rows).convergenceNorm R ≤ 1
    refine NonnegKernel.convergenceNorm_le_one fun n => ?_
    have hpow := NonnegKernel.pow_smul_le_pow_smul_of_smul_le (K := G.meanMatrix Q.rows)
      (x := 1) (r := 1) (by rw [one_smul]; exact hM1) n
    rw [one_pow, one_smul] at hpow
    calc (G.meanMatrix Q.rows ^ n) R R ≤ ∑' S, (G.meanMatrix Q.rows ^ n) R S := ENNReal.le_tsum R
      _ = (G.meanMatrix Q.rows ^ n • (1 : V → ℝ≥0∞)) R := by
          rw [NonnegKernel.smul_apply]; simp
      _ ≤ 1 := hpow R
  have hreach : ∀ R, ∃ k, (J ^ k • g) R ≠ 0 := fun R => by
    obtain ⟨k, hk⟩ := hJirr.exists_pow_apply_ne_zero R S₀
    refine ⟨k, ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero hk hS₀)) ?_)⟩
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum S₀
  choose k hk using hreach
  obtain ⟨R₂, hR₂⟩ := Finite.exists_min
    (fun R => ∑ j ∈ Finset.range (Finset.univ.sup k + 1), (J ^ j • g) R)
  have hε0 : ∑ j ∈ Finset.range (Finset.univ.sup k + 1), (J ^ j • g) R₂ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hk R₂))
      (Finset.single_le_sum (f := fun j => (J ^ j • g) R₂) (fun _ _ => bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ R₂))))))
  exact exists_linftyNorm_pow_markMeanKernel_markDualRows_le (fun R => (Q.tsum_rows R).le) hfix
    ha hlow hup hε0 fun R => hR₂ R

/-- **The conditioned law is of finite expected size at finitely many rules** (the safe
conditioned law, at countably many productions): finitely many rules, an irreducible mean matrix,
a law that does not finish, and finishing probabilities positive at every rule. -/
theorem hasFiniteExpectedSize_extinctionDualRows_of_finite [Finite V] (Q : G.ProperLaw)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    (hfin : ¬ G.IsFinishing Q.rows) : G.HasFiniteExpectedSize (G.extinctionDualRows Q.rows) :=
  fun R => by
    obtain ⟨C, r, hC, hr, h⟩ :=
      exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le_of_finite Q hq hirr hfin
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'))
      (NonnegKernel.potential_one_le_of_linftyNorm_pow_le h R)

/-! ### Lumpable laws -/

/-- **The conditioned law of a lumpable law is of finite expected size** when the quotient on
finitely many classes is irreducible and the law does not finish: a law lumpable along a
surjective class map `π` onto a finite set of classes, with irreducible class mean matrix
`M_𝔓`, finishing probabilities positive at every rule, and not finishing. The proof runs the
theorem for finitely many rules on the quotient law and lifts it back. -/
theorem hasFiniteExpectedSize_extinctionDualRows_of_isLumpable {W : Type*} [Countable W]
    [Finite W] {Q : G.ProperLaw} {π : V → W} (h : G.IsLumpable Q.rows π)
    (hπ : Function.Surjective π) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.lumpedMeanMatrix Q.rows π).IsIrreducible) (hfin : ¬ G.IsFinishing Q.rows) :
    G.HasFiniteExpectedSize (G.extinctionDualRows Q.rows) := by
  have hl := ProperLaw.isLumpingOf_lumpedLaw h
  have hq' : ∀ a, 0 < (Q.lumpedSkeleton π).extinctionVector (Q.lumpedLaw π).rows a := fun a => by
    obtain ⟨R, rfl⟩ := hπ a
    have := congrFun hl.extinctionVector_eq_comp R
    rw [Function.comp_apply] at this
    rw [← this]
    exact hq R
  have hirr' : ((Q.lumpedSkeleton π).meanMatrix (Q.lumpedLaw π).rows).IsIrreducible := by
    rw [ProperLaw.meanMatrix_lumpedLaw]
    exact hirr
  have hfin' : ¬ (Q.lumpedSkeleton π).IsFinishing (Q.lumpedLaw π).rows := by
    rwa [← hl.isFinishing_iff hπ]
  exact (hl.extinctionDualRows.hasFiniteExpectedSize_iff hπ).mpr
    (hasFiniteExpectedSize_extinctionDualRows_of_finite (Q.lumpedLaw π) hq' hirr' hfin')

end CountableSkeleton

end PricedGrammars
