/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Pricing.SizeTiltLimitMiddle
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.LastClassPerron
import PricedGrammars.Classical.NonnegMatrix.ResolventQuotientLimit
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.CyclicBlockRadiusClass
import PricedGrammars.Pricing.ExchangeRateAtWall
import PricedGrammars.Pricing.ExchangeRateAtWallClasses
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.SafeTiltWall

/-!
# The limits of the exchange rate at the wall fill one closed range

At a critical law each critical class that leads to no other critical class has its own left Perron
vector and its own quotient of charges per node. When the start reaches several of these classes,
the *critical classes of height one*, the exchange rate between two charges may depend on the
approach, but only within their range: along every approach its distance from the interval between
the least and the greatest of the quotients tends to zero. And every value of the interval is a
limit along some approach by safe laws. So the set of limits is that closed interval, and the same
holds for the entropy per unit of expected charge.

The visits divided by their total have limit points, and each of these is a left eigenvector of the
mean matrix of the limit law. A nonnegative left eigenvector is a sum of such vectors, one for each
critical class of height one, each zero off the rules its class reaches. So the quotient read at a
limit point lies between the least and the greatest quotient of these classes.

## Main definitions

* `Skeleton.IsHeightOneCriticalComponent` — a critical component the start reaches and that reaches
  no other critical component; `Skeleton.isHeightOneCriticalComponent_iff` writes it out.

## Main results

* `Skeleton.eventually_discountedExpectedCharge_div_mem_Ioo` — along every approach, at share scales
  tending to any `r`, the quotient of two expected charges enters every open interval that holds the
  quotients of the last classes: those of radius `r` that lead to no other class of radius `r`.
* `Skeleton.eventually_exchangeRate_mem_Ioo`, `Skeleton.eventually_entropyRatePerCharge_mem_Ioo` —
  the same at share scale one, for the exchange rate and the entropy per unit of expected charge.
* `Skeleton.setOf_tendsto_exchangeRate_eq_Icc`, `Skeleton.setOf_tendsto_entropyRatePerCharge_eq_Icc`
  — on a productive skeleton, at a strictly positive proper law of radius at most one with a
  critical component of height one, the limits along sequences of safe laws are exactly the closed
  interval from the least to the greatest quotient of the critical classes of height one.

## Modeling decisions

* In the approach theorems the upper and the lower bound are hypotheses on every left Perron vector
  that vanishes off what such a class reaches. Up to a factor there is one for each class
  (`Matrix.exists_eq_mul_of_forall_isClass_reachable`, at the set the class reaches), and the
  quotients do not see the factor.
* The approach theorems ask of the limit law that the start reaches some critical class through
  productions of positive probability; it need not be strictly positive. Which of the classes count
  is read off the rules the start reaches in the grammar.
* In the two equalities the critical classes of height one that the start reaches enter as a finite
  set `𝓛` of cyclic components with the property that defines them, and each comes with a left
  Perron vector.
* A critical component of height one reaches no other critical component; at a strictly positive law
  it is a critical class whose `DepthTail.classHeight` is one
  (`Skeleton.isHeightOneCriticalComponent_iff_classHeight_eq_one`). The maximal critical components
  of `Skeleton.maximalCritical_structure` are those that no other one reaches; in a chain the two
  differ.

## Scope

* In the two equalities the skeleton is productive and `Q` is proper and strictly positive with
  radius at most one.
* `𝓛` has one or more members; with one the interval is a point.
* The speed at which the rate enters the range is not given.

## Tags

exchange rate, wall, critical class, left Perron vector, entropy per unit of charge, range of limits
-/

@[expose] public section

open Filter Topology Matrix

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- **Readings per unit of charge stay in the range of the last classes.** The common form of the
theorems below, for vectors `β t → b`, one value for each rule, and share scales `σ t → r`. The last
classes are the classes of radius `r` within the reach of `s` that lead to no other class of radius
`r`. If the quotients `Σ_R u(R)·b(R) / Σ_R u(R)·d^A(R)` of the last classes lie strictly between
`a₁` and `a₂`, so does, eventually along the approach, the quotient of the reading
`((σ t − M_{Q t})⁻¹ β t)(s)` by the expected charge from `s`. Here `Q t` are proper laws tending to
`Q'`, each `σ t` is above the radius of the mean matrix of `Q t`, `s` reaches some class of radius
`r` of the mean matrix of `Q'` through productions of positive probability, `A` is a positive
charge, and in the quotients `u` runs over the nonzero left eigenvectors `u ≥ 0` at `r` that vanish
off the rules the class reaches. -/
theorem eventually_inv_mulVec_div_discountedExpectedCharge_mem_Ioo {Q : ι → G.ProdFun} {σ : ι → ℝ}
    {Q' : G.ProdFun} {r : ℝ} {s : V} (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t)
    (hQt : Tendsto Q l (𝓝 Q')) (hσt : Tendsto σ l (𝓝 r))
    (hs : ∃ C : Finset V, (G.meanMatrix Q').IsClass C ∧ (G.meanMatrix Q').componentRadius C = r ∧
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {β : ι → V → ℝ} {b : V → ℝ} (hβ : Tendsto β l (𝓝 b))
    {a₁ a₂ : ℝ}
    (hval : ∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = r →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
      (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = r →
        (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
      ∀ u : V → ℝ, (∀ R, 0 ≤ u R) → u ≠ 0 →
        (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
        (∀ S, (u ᵥ* G.meanMatrix Q') S = r * u S) →
        a₁ < (∑ R, u R * b R) / ∑ R, u R * G.chargePerNode A Q' R ∧
          (∑ R, u R * b R) / ∑ R, u R * G.chargePerNode A Q' R < a₂) :
    ∀ᶠ t in l, ((σ t • 1 - G.meanMatrix (Q t))⁻¹ *ᵥ β t) s /
      G.discountedExpectedCharge A (Q t) (σ t) s ∈ Set.Ioo a₁ a₂ := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hQ' := G.isClosed_setOf_isProperLaw.mem_of_tendsto hQt hQ
  have hM := G.meanMatrix_nonneg hQ'.1
  obtain ⟨C₀, hC₀, hC₀r, hsC₀⟩ := hs
  have hρ := realRadius_eq_of_tendsto hσ hQ'.1 hQt hσt hC₀r
  have hr : 0 < r := (vecMul_eq_smul_block hM (Finset.coe_nonempty.1 hC₀.nonempty)
    ((hC₀.isBlockClass hM).isIrreducible_submatrix hM) hC₀r).1
  have hnn : ∀ᶠ t in l, ∀ R (p : G.Production R), 0 ≤ Q t R p := hQ.mono fun t ht => ht.1
  have hdA : Tendsto (fun t => G.chargePerNode A (Q t)) l (𝓝 (G.chargePerNode A Q')) :=
    tendsto_chargePerNode (tendsto_const_nhds (x := A)) hQt
  -- a reading is in the end positive if it is positive over the vector of every last class
  have key : ∀ {c : ι → V → ℝ} {c' : V → ℝ}, Tendsto c l (𝓝 c') →
      (∀ w : V → ℝ, (∀ R, 0 ≤ w R) → w ≠ 0 →
        (∀ R ∉ {R | Relation.ReflTransGen (Condensation.Refs G) s R}, w R = 0) →
        (∀ S, (w ᵥ* G.meanMatrix Q') S = r * w S) → 0 < ∑ R, w R * c' R) →
      ∀ᶠ t in l, 0 < ((σ t • (1 : Matrix V V ℝ) - G.meanMatrix (Q t))⁻¹ *ᵥ c t) s :=
    fun hc hpos => eventually_inv_smul_one_sub_mulVec_pos
      (hnn.mono fun t ht => G.meanMatrix_nonneg ht) hσ
      ((G.continuous_meanMatrix.tendsto _).comp hQt) hσt
      (hnn.mono fun t ht => forwardClosed_meanMatrix_reach ht s)
      Relation.ReflTransGen.refl (tendsto_sum_inv_atTop_of_discountedExpectedCharge hnn hσ hQt
        (tendsto_discountedExpectedCharge_atTop_of_componentRadius hQ hσ hQt hσt hA
          (usedReaches_of_mem_isClass hQ'.1 hC₀ hsC₀) hC₀r.ge)) hc hpos
  have key2 : ∀ {c : ι → V → ℝ} {c' : V → ℝ}, Tendsto c l (𝓝 c') →
      (∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = r →
        (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
        (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = r →
          (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
        ∀ u : V → ℝ, (∀ R, 0 ≤ u R) → u ≠ 0 →
          (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
          (∀ S, (u ᵥ* G.meanMatrix Q') S = r * u S) → 0 < ∑ R, u R * c' R) →
      ∀ᶠ t in l, 0 < ((σ t • (1 : Matrix V V ℝ) - G.meanMatrix (Q t))⁻¹ *ᵥ c t) s :=
    fun hc hpos => key hc fun w hw0 hwne hwS hwr =>
      sum_mul_pos_of_forall_last_class hM hρ hr (fun C hC hCr hCS => by
        obtain ⟨T, hT⟩ := hC.nonempty
        exact hpos C hC hCr ⟨T, Finset.mem_coe.1 hT, hCS hT⟩) w hw0 hwne hwS hwr
  have h1 := key hdA fun w hw0 hwne _ _ => sum_mul_chargePerNode_pos hA hQ' hw0 hwne
  have h2 := key2 (hβ.sub (hdA.const_smul a₁)) fun C hC hCr hsC hCl u hu0 hune huC hur => by
    have h3 := (hval C hC hCr hsC hCl u hu0 hune huC hur).1
    rw [lt_div_iff₀ (sum_mul_chargePerNode_pos hA hQ' hu0 hune)] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum] at h3
    refine sub_pos.2 (lt_of_eq_of_lt (Finset.sum_congr rfl fun R _ => ?_) h3)
    ring
  have h4 := key2 ((hdA.const_smul a₂).sub hβ) fun C hC hCr hsC hCl u hu0 hune huC hur => by
    have h3 := (hval C hC hCr hsC hCl u hu0 hune huC hur).2
    rw [div_lt_iff₀ (sum_mul_chargePerNode_pos hA hQ' hu0 hune)] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum] at h3
    refine sub_pos.2 (lt_of_lt_of_eq h3 (Finset.sum_congr rfl fun R _ => ?_))
    ring
  filter_upwards [hnn, hσ, h1, h2, h4] with t hn hs h1 h2 h4
  rw [discountedExpectedCharge_eq_inv_mulVec _ hn hs]
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h4
  exact ⟨(lt_div_iff₀ h1).2 (by linarith), (div_lt_iff₀ h1).2 (by linarith)⟩

/-- **The quotient of two expected charges stays in the range of the last classes.** Let proper laws
`Q t` tend to `Q'` and share scales `σ t` above the radii of their mean matrices tend to `r`, and
let `s` reach some class of radius `r` through productions of positive probability. Suppose that for
every class `C` of radius `r` within the reach of `s` that leads to no other class of radius `r`,
and every nonzero left eigenvector `u ≥ 0` at `r` that vanishes off the rules `C` reaches, the
quotient `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)` lies strictly between `a₁` and `a₂`. Then so does,
eventually along the approach, the quotient of the expected charges from `s`. Here `A`, in the
denominator, is a positive charge. -/
theorem eventually_discountedExpectedCharge_div_mem_Ioo {Q : ι → G.ProdFun} {σ : ι → ℝ}
    {Q' : G.ProdFun} {r : ℝ} {s : V} (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t)
    (hQt : Tendsto Q l (𝓝 Q')) (hσt : Tendsto σ l (𝓝 r))
    (hs : ∃ C : Finset V, (G.meanMatrix Q').IsClass C ∧ (G.meanMatrix Q').componentRadius C = r ∧
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun) {a₁ a₂ : ℝ}
    (hval : ∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = r →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
      (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = r →
        (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
      ∀ u : V → ℝ, (∀ R, 0 ≤ u R) → u ≠ 0 →
        (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
        (∀ S, (u ᵥ* G.meanMatrix Q') S = r * u S) →
        a₁ < (∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R ∧
          (∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R < a₂) :
    ∀ᶠ t in l, G.discountedExpectedCharge B (Q t) (σ t) s /
      G.discountedExpectedCharge A (Q t) (σ t) s ∈ Set.Ioo a₁ a₂ := by
  filter_upwards [eventually_inv_mulVec_div_discountedExpectedCharge_mem_Ioo hQ hσ hQt hσt hs hA
    (tendsto_chargePerNode (tendsto_const_nhds (x := B)) hQt) hval, hQ, hσ] with t h1 h2 h3
  rwa [discountedExpectedCharge_eq_inv_mulVec B h2.1 h3]

/-- The common form of the two theorems below, at share scale one. Here `Q t` are proper subcritical
laws tending to `Q'`, `s` reaches some critical class of `Q'` through productions of positive
probability, the vectors `β t` tend to `b`, `A` is a positive charge, and
`Σ_R u(R)·b(R) / Σ_R u(R)·d^A(R)` lies strictly between `a₁` and `a₂` for every critical class
within the reach of `s` that leads to no other critical class, and every left Perron vector `u` that
vanishes off the rules it reaches; then the quotient of the reading `((1 − M_{Q t})⁻¹ β t)(s)` by
the expected charge from `s` eventually lies strictly between them. -/
theorem eventually_inv_mulVec_div_expectedCharge_mem_Ioo {Q : ι → G.ProdFun}
    {Q' : G.ProdFun} {s : V} (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t)) (hQt : Tendsto Q l (𝓝 Q'))
    (hs : ∃ C : Finset V, (G.meanMatrix Q').IsClass C ∧ (G.meanMatrix Q').componentRadius C = 1 ∧
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {β : ι → V → ℝ} {b : V → ℝ} (hβ : Tendsto β l (𝓝 b))
    {a₁ a₂ : ℝ}
    (hval : ∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = 1 →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
      (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
        (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
      ∀ u : V → ℝ, G.IsLeftPerronVector Q' u →
        (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
        a₁ < (∑ R, u R * b R) / ∑ R, u R * G.chargePerNode A Q' R ∧
          (∑ R, u R * b R) / ∑ R, u R * G.chargePerNode A Q' R < a₂) :
    ∀ᶠ t in l, ((1 - G.meanMatrix (Q t))⁻¹ *ᵥ β t) s / G.expectedCharge A (Q t) s ∈
      Set.Ioo a₁ a₂ := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < 1 :=
    hsub.mono fun t ht => (realRadius_lt_one_iff _).2 ht
  have hρ : (G.meanMatrix Q').realRadius = 1 := by
    obtain ⟨C, -, hC, -⟩ := hs
    exact realRadius_eq_one_of_tendsto hsub
      (G.isClosed_setOf_isProperLaw.mem_of_tendsto hQt hQ).1 hQt hC
  filter_upwards [eventually_inv_mulVec_div_discountedExpectedCharge_mem_Ioo (σ := fun _ => 1) hQ hσ
    hQt tendsto_const_nhds hs hA hβ fun C hC hCr hsC hCl u hu0 hune huC hur =>
      hval C hC hCr hsC hCl u ⟨hu0, hune, by rw [hρ]; exact funext hur⟩ huC, hQ, hσ, hsub]
    with t h1 h2 h3 h4
  rwa [discountedExpectedCharge_eq_inv_mulVec A h2.1 h3, one_smul,
    ← CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec h4] at h1

/-- **Along every approach the exchange rate enters the range of the critical classes of height
one.** Let proper subcritical laws `Q t` tend to `Q'`, and let `s` reach some critical class of `Q'`
through productions of positive probability. Suppose that for every critical class `C` within the
reach of `s` that leads to no other critical class, and every left Perron vector `u` that vanishes
off the rules `C` reaches, the quotient `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)` lies strictly between
`a₁` and `a₂`. Then so does, eventually along the approach, the exchange rate from `s`. Here `A` is
a positive charge. -/
theorem eventually_exchangeRate_mem_Ioo {Q : ι → G.ProdFun} {Q' : G.ProdFun} {s : V}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t)) (hQt : Tendsto Q l (𝓝 Q'))
    (hs : ∃ C : Finset V, (G.meanMatrix Q').IsClass C ∧ (G.meanMatrix Q').componentRadius C = 1 ∧
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun) {a₁ a₂ : ℝ}
    (hval : ∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = 1 →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
      (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
        (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
      ∀ u : V → ℝ, G.IsLeftPerronVector Q' u →
        (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
        a₁ < (∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R ∧
          (∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R < a₂) :
    ∀ᶠ t in l, G.exchangeRate (Q t) A B s ∈ Set.Ioo a₁ a₂ := by
  filter_upwards [eventually_inv_mulVec_div_expectedCharge_mem_Ioo hQ hsub hQt hs hA
    (tendsto_chargePerNode (tendsto_const_nhds (x := B)) hQt) hval, hsub] with t h1 h2
  rwa [exchangeRate_eq, CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec h2 B]

/-- **Along every approach the entropy per unit of expected charge enters the range of the critical
classes of height one**: the statement of `Skeleton.eventually_exchangeRate_mem_Ioo` for the
quotients `Σ_R u(R)·H(R) / Σ_R u(R)·d^A(R)`, with `H(R)` the entropy of the row of `R` under `Q'`.
Here `Q t` are proper subcritical laws tending to `Q'`, `s` reaches some critical class of `Q'`
through productions of positive probability, `A` is a positive charge, and the quotient lies
strictly between `a₁` and `a₂` for every critical class within the reach of `s` that leads to no
other critical class and every left Perron vector `u` that vanishes off the rules it reaches; then
the entropy per unit of expected charge from `s` eventually lies strictly between them.
-/
theorem eventually_entropyRatePerCharge_mem_Ioo {Q : ι → G.ProdFun} {Q' : G.ProdFun} {s : V}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t)) (hQt : Tendsto Q l (𝓝 Q'))
    (hs : ∃ C : Finset V, (G.meanMatrix Q').IsClass C ∧ (G.meanMatrix Q').componentRadius C = 1 ∧
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {a₁ a₂ : ℝ}
    (hval : ∀ C : Finset V, (G.meanMatrix Q').IsClass C → (G.meanMatrix Q').componentRadius C = 1 →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
      (∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
        (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q').Reachable T T') → K = C) →
      ∀ u : V → ℝ, G.IsLeftPerronVector Q' u →
        (∀ R, u R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q').Reachable T R) →
        a₁ < (∑ R, u R * DerivationLaw.ruleEntropy G Q' R) / ∑ R, u R * G.chargePerNode A Q' R ∧
          (∑ R, u R * DerivationLaw.ruleEntropy G Q' R) / ∑ R, u R * G.chargePerNode A Q' R <
            a₂) :
    ∀ᶠ t in l, G.entropyRatePerCharge (Q t) A s ∈ Set.Ioo a₁ a₂ := by
  filter_upwards [eventually_inv_mulVec_div_expectedCharge_mem_Ioo hQ hsub hQt hs hA
    ((continuous_ruleEntropy.tendsto Q').comp hQt) hval, hQ, hsub] with t h1 h2 h3
  rwa [entropyRatePerCharge_eq, derivationEntropy_eq_inv_mulVec h2 h3]

/-! ### The set of limits -/

variable (G) in
/-- **A critical component of height one for the start `s`**: a critical component
(`Skeleton.IsCriticalComponent`: a cyclic component of block radius one under `Q`) that `s` reaches
and that reaches no other critical component. -/
def IsHeightOneCriticalComponent (Q : G.ProdFun) (s : V) (C : Finset V) : Prop :=
  G.IsCriticalComponent Q C ∧
    (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) ∧
    ∀ K, G.IsCriticalComponent Q K →
      (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C

/-- A critical component of height one that the start reaches, with the cyclic components and their
block radii written out. -/
theorem isHeightOneCriticalComponent_iff {Q : G.ProdFun} {s : V} {C : Finset V} :
    G.IsHeightOneCriticalComponent Q s C ↔
      C ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C = 1 ∧
        (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) ∧
        ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
          (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C := by
  simp only [IsHeightOneCriticalComponent, IsCriticalComponent, and_assoc, and_imp]

/-- **The height of the class.** At a strictly positive law the critical components of height one
for `s`, those that `s` reaches and that reach no other critical component, are exactly the critical
classes of height one of the mean matrix that `s` reaches. -/
theorem isHeightOneCriticalComponent_iff_classHeight_eq_one {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {s : V} {C : Finset V} :
    G.IsHeightOneCriticalComponent Q s C ↔ DepthTail.classHeight (G.meanMatrix Q) (C : Set V) = 1 ∧
      ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T := by
  classical
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hQ R p).le
  have hreach : ∀ {S T : V}, (G.meanMatrix Q).Reachable S T →
      Relation.ReflTransGen (Condensation.Refs G) S T := fun h =>
    (Condensation.reach_of_reaches_meanMatrix G (fun R p => (hQ R p).le) h).to_reflTransGen
  have hmat : ∀ {S T : V}, Relation.ReflTransGen (Condensation.Refs G) S T →
      S = T ∨ (G.meanMatrix Q).Reachable S T := fun h => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · exact Or.inl h.symm
    obtain ⟨k, hk, hkp⟩ := PathClassPressure.exists_pow_pos_of_reach hQ 1 h
    rw [poweredMatrix_one] at hkp
    exact Or.inr ⟨k, Nat.pos_of_ne_zero hk, hkp⟩
  constructor
  · rintro ⟨hC, hs, hlast⟩
    have hC' := (isCriticalComponent_iff_isCriticalClass hQ).1 hC
    refine ⟨le_antisymm (not_lt.1 fun h => ?_) (DepthTail.one_le_classHeight hM hC'), hs⟩
    obtain ⟨K, hK, ⟨hne, c, hc, k, hk, hr⟩, -⟩ := DepthTail.exists_classAbove_of_two_le hM h
    have hKf : (K.toFinite.toFinset : Set V) = K := K.toFinite.coe_toFinset
    refine hne ?_
    rw [← hlast K.toFinite.toFinset ((isCriticalComponent_iff_isCriticalClass hQ).2 (hKf.symm ▸ hK))
      ⟨c, hc, k, K.toFinite.mem_toFinset.2 hk, hreach hr⟩, hKf]
  · rintro ⟨h1, hs⟩
    have hC' : DepthTail.IsCriticalClass (G.meanMatrix Q) (C : Set V) := by
      by_contra h
      rw [DepthTail.classHeight_eq_zero_of_not_isCriticalClass h] at h1
      exact zero_ne_one h1
    refine ⟨(isCriticalComponent_iff_isCriticalClass hQ).2 hC', hs, fun K hK hCK => ?_⟩
    by_contra hne
    have hK' := (isCriticalComponent_iff_isCriticalClass hQ).1 hK
    obtain ⟨T, hT, T', hT', hr⟩ := hCK
    have hr' : (G.meanMatrix Q).Reachable T T' :=
      (hmat hr).elim (fun e => (hC'.1.connected T hT T hT).trans hM
        (e ▸ (hC'.1.connected T hT T hT))) id
    have := DepthTail.classHeight_lt_of_classAbove hM hC' hK'
      ⟨fun e => hne (Finset.coe_injective e.symm), T, hT, T', hT', hr'⟩
    have := DepthTail.one_le_classHeight hM hK'
    omega

/-- **The limits fill the closed range of the critical components of height one.** The common form
of the two theorems below, on a productive skeleton, at a strictly positive proper law `Q` of radius
at most one with a critical component of height one and at a positive charge `A`, for the readings
`((1 − M_P)⁻¹ β P)(s)` of vectors `β P` that vary continuously with the law `P` and whose value at a
rule depends only on the row of the rule. Here `𝓛` is the set of the critical components of height
one for `s`, each `C ∈ 𝓛` has a left Perron vector `u_C` that vanishes off the rules `C` reaches,
and the range runs from the least to the greatest of the quotients
`Σ_R u_C(R)·β_Q(R) / Σ_R u_C(R)·d^A(R)`. -/
theorem setOf_tendsto_inv_mulVec_div_expectedCharge_eq_Icc (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {s : V} {𝓛 : Finset (Finset V)} (h𝓛 : ∀ C, C ∈ 𝓛 ↔ G.IsHeightOneCriticalComponent Q s C)
    (hne : 𝓛.Nonempty) {u : Finset V → V → ℝ} (hu : ∀ C ∈ 𝓛, G.IsLeftPerronVector Q (u C))
    (huC : ∀ C ∈ 𝓛, ∀ R, u C R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {β : G.ProdFun → V → ℝ} (hβ : Continuous β)
    (hloc : ∀ P P' : G.ProdFun, ∀ T, P T = P' T → β P T = β P' T) :
    {x : ℝ | ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => ((1 - G.meanMatrix (P n))⁻¹ *ᵥ β (P n)) s / G.expectedCharge A (P n) s)
        atTop (𝓝 x)} =
      Set.Icc (𝓛.inf' hne fun C => (∑ R, u C R * β Q R) / ∑ R, u C R * G.chargePerNode A Q R)
        (𝓛.sup' hne fun C => (∑ R, u C R * β Q R) / ∑ R, u C R * G.chargePerNode A Q R) := by
  classical
  set ρ : Finset V → ℝ := fun C =>
    (∑ R, u C R * β Q R) / ∑ R, u C R * G.chargePerNode A Q R with hρdef
  have hM := G.meanMatrix_nonneg hQp.1
  ext x
  constructor
  · rintro ⟨P, hP, hPQ, hlim⟩
    obtain ⟨C₀, hC₀⟩ := hne
    obtain ⟨⟨hC₀c, hC₀r⟩, ⟨T₀, hT₀, hsT₀⟩, -⟩ := (h𝓛 C₀).1 hC₀
    have hQρ : (G.meanMatrix Q).realRadius = 1 :=
      le_antisymm hcrit (hC₀r ▸ componentRadius_le_realRadius hM C₀)
    have hreach : ∀ {T R : V}, (G.meanMatrix Q).Reachable T R →
        Relation.ReflTransGen (Condensation.Refs G) T R := fun {T R} ⟨k, _, hk⟩ =>
      (forwardClosed_meanMatrix_reach hQp.1 T).mem_of_pow_pos hM k Relation.ReflTransGen.refl hk
    -- up to a factor a critical component of height one carries one vector, so one quotient
    have hquot : ∀ C : Finset V, (G.meanMatrix Q).IsClass C →
        (G.meanMatrix Q).componentRadius C = 1 →
        (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T) →
        (∀ K : Finset V, (G.meanMatrix Q).IsClass K → (G.meanMatrix Q).componentRadius K = 1 →
          (∃ T ∈ C, ∃ T' ∈ K, (G.meanMatrix Q).Reachable T T') → K = C) →
        ∀ v : V → ℝ, G.IsLeftPerronVector Q v →
          (∀ R, v R ≠ 0 → ∃ T ∈ C, (G.meanMatrix Q).Reachable T R) →
          C ∈ 𝓛 ∧ (∑ R, v R * β Q R) / ∑ R, v R * G.chargePerNode A Q R = ρ C := by
      intro C hC hCr hsC hCl v hv hvC
      have hC𝓛 : C ∈ 𝓛 := (h𝓛 C).2 ⟨⟨(mem_cycComponents_iff_isClass_meanMatrix hQ).2 hC, hCr⟩, hsC,
        fun K ⟨hK, hKr⟩ ⟨T, hT, T', hT', h⟩ => by
          have hK' := (mem_cycComponents_iff_isClass_meanMatrix hQ).1 hK
          refine hCl K hK' hKr ⟨T, hT, T', hT', ?_⟩
          obtain ⟨T₁, rfl, h1⟩ : ∃ T₁, T₁ = T' ∧ (G.meanMatrix Q).Reachable T T₁ := by
            refine ⟨T', rfl, ?_⟩
            clear hT'
            induction h with
            | refl => exact hC.connected T hT T hT
            | tail _ h ih => exact ih.trans hM (reachable_of_apply_pos
                ((G.meanMatrix_pos_iff hQp.1 _ _).2 ⟨h.choose, hQ _ _, h.choose_spec⟩))
          exact h1⟩
      refine ⟨hC𝓛, ?_⟩
      have hS : (G.meanMatrix Q).ForwardClosed
          {R | ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R} := fun R ⟨T, hT, hR⟩ S h =>
        ⟨T, hT, forwardClosed_meanMatrix_reach hQp.1 T R hR S h⟩
      have heig : ∀ {w : V → ℝ}, G.IsLeftPerronVector Q w →
          ∀ S, (w ᵥ* G.meanMatrix Q) S = 1 * w S := fun hw S => by
        rw [hw.2.2, hQρ, one_smul, one_mul]
      obtain ⟨c, hc⟩ := exists_eq_mul_of_forall_isClass_reachable hM hC hCr hS
        (fun K hK hKr hKS => by
          obtain ⟨T', hT'⟩ := hK.nonempty
          obtain ⟨T, hT, h⟩ := hKS hT'
          have hKr' : (G.meanMatrix Q).componentRadius K = 1 :=
            le_antisymm (hQρ ▸ componentRadius_le_realRadius hM K) hKr
          have hKC := ((h𝓛 C).1 hC𝓛).2.2 K
            ⟨(mem_cycComponents_iff_isClass_meanMatrix hQ).2 hK, hKr'⟩
            ⟨T, hT, T', Finset.mem_coe.1 hT', h⟩
          subst hKC
          exact ⟨T, hT, T, hT, hC.connected T hT T hT⟩)
        (hu C hC𝓛).1 (hu C hC𝓛).2.1 (fun R hR => by_contra fun h => hR (huC C hC𝓛 R h))
        (heig (hu C hC𝓛)) v hv.1 (fun R hR => by_contra fun h => hR (by
          obtain ⟨T, hT, hTR⟩ := hvC R h
          exact ⟨T, hT, hreach hTR⟩)) (heig hv)
      have hc0 : c ≠ 0 := fun h0 => hv.2.1 (funext fun R => by rw [hc R, h0, zero_mul]; rfl)
      simp only [hρdef, hc, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc0]
    have hrange : ∀ a₁ < 𝓛.inf' ⟨C₀, hC₀⟩ ρ, ∀ a₂ > 𝓛.sup' ⟨C₀, hC₀⟩ ρ, x ∈ Set.Icc a₁ a₂ := by
      intro a₁ ha₁ a₂ ha₂
      have hev := eventually_inv_mulVec_div_expectedCharge_mem_Ioo (s := s)
        (Eventually.of_forall fun n => (hP n).1) (Eventually.of_forall fun n => (hP n).2.2) hPQ
        ⟨C₀, (mem_cycComponents_iff_isClass_meanMatrix hQ).1 hC₀c, hC₀r, T₀, hT₀,
          usedReaches_of_reflTransGen hQ hsT₀⟩ hA ((hβ.tendsto Q).comp hPQ) (a₁ := a₁) (a₂ := a₂)
        fun C hC hCr hsC hCl v hv hvC => by
          obtain ⟨hC𝓛, hq⟩ := hquot C hC hCr hsC hCl v hv hvC
          rw [hq]
          exact ⟨ha₁.trans_le (Finset.inf'_le ρ hC𝓛), (Finset.le_sup' ρ hC𝓛).trans_lt ha₂⟩
      exact ⟨ge_of_tendsto hlim (hev.mono fun n hn => hn.1.le),
        le_of_tendsto hlim (hev.mono fun n hn => hn.2.le)⟩
    exact ⟨le_of_forall_lt fun a ha => by
        obtain ⟨a', h1, h2⟩ := exists_between ha
        exact h1.trans_le (hrange a' h2 _ (lt_add_one _)).1,
      le_of_forall_gt fun a ha => by
        obtain ⟨a', h1, h2⟩ := exists_between ha
        exact (hrange _ (sub_one_lt _) a' h1).2.trans_lt h2⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨C, hC, hCi⟩ := Finset.exists_mem_eq_inf' hne ρ
    obtain ⟨D, hD, hDs⟩ := Finset.exists_mem_eq_sup' hne ρ
    obtain ⟨⟨hCc, hCr⟩, hsC, hCl⟩ := (h𝓛 C).1 hC
    obtain ⟨⟨hDc, hDr⟩, hsD, hDl⟩ := (h𝓛 D).1 hD
    refine exists_safe_approach_tendsto_inv_mulVec_div_expectedCharge hprod hQp hQ hcrit hCc hCr hDc
      hDr (fun K hK hKr => hCl K ⟨hK, hKr⟩) (fun K hK hKr => hDl K ⟨hK, hKr⟩) hsC hsD
      (hu C hC) (huC C hC) (hu D hD) (huC D hD) hA hβ hloc ?_
    exact Set.Icc_subset_uIcc ⟨hCi.symm.trans_le hx1, hx2.trans hDs.le⟩

/-- **The limits of the exchange rate at the wall are exactly the closed range of the critical
components of height one.** On a productive skeleton let `Q` be proper and strictly positive with
radius at most one, let `𝓛` be the critical components of height one for `s`, one or more, and give
each `C ∈ 𝓛` a left Perron vector `u_C` that vanishes off the rules `C` reaches. For a positive
charge `A` and a charge `B`, the limits of the exchange rate from `s` along sequences of safe laws
that tend to `Q` are the points of the closed interval from the least to the greatest of the
quotients `Σ_R u_C(R)·d^B(R) / Σ_R u_C(R)·d^A(R)`. -/
theorem setOf_tendsto_exchangeRate_eq_Icc (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {s : V} {𝓛 : Finset (Finset V)} (h𝓛 : ∀ C, C ∈ 𝓛 ↔ G.IsHeightOneCriticalComponent Q s C)
    (hne : 𝓛.Nonempty) {u : Finset V → V → ℝ} (hu : ∀ C ∈ 𝓛, G.IsLeftPerronVector Q (u C))
    (huC : ∀ C ∈ 𝓛, ∀ R, u C R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    {x : ℝ | ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.exchangeRate (P n) A B s) atTop (𝓝 x)} =
      Set.Icc
        (𝓛.inf' hne fun C =>
          (∑ R, u C R * G.chargePerNode B Q R) / ∑ R, u C R * G.chargePerNode A Q R)
        (𝓛.sup' hne fun C =>
          (∑ R, u C R * G.chargePerNode B Q R) / ∑ R, u C R * G.chargePerNode A Q R) := by
  rw [← setOf_tendsto_inv_mulVec_div_expectedCharge_eq_Icc hprod hQp hQ hcrit h𝓛 hne hu huC hA
    (β := fun P => G.chargePerNode B P)
    (continuous_iff_continuousAt.2 fun P => tendsto_chargePerNode tendsto_const_nhds tendsto_id)
    fun P P' T h => by rw [chargePerNode_apply, chargePerNode_apply, h]]
  ext x
  refine exists_congr fun P => and_congr_right fun hP => and_congr_right fun _ =>
    tendsto_congr fun n => ?_
  rw [exchangeRate_eq, CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec (hP n).2.2 B]

/-- **The limits of the entropy per unit of expected charge at the wall are exactly the closed range
of the critical components of height one**: the statement of
`Skeleton.setOf_tendsto_exchangeRate_eq_Icc`, under the same hypotheses, for the quotients
`Σ_R u_C(R)·H(R) / Σ_R u_C(R)·d^A(R)`, with `H(R)` the entropy of the row of `R` under `Q`. Here the
skeleton is productive, `Q` is proper and strictly positive with radius at most one, `𝓛` is the set
of critical components of height one for `s`, one or more, each `u_C` is a left Perron vector that
vanishes off the rules `C` reaches, and `A` is a positive charge. -/
theorem setOf_tendsto_entropyRatePerCharge_eq_Icc (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {s : V} {𝓛 : Finset (Finset V)} (h𝓛 : ∀ C, C ∈ 𝓛 ↔ G.IsHeightOneCriticalComponent Q s C)
    (hne : 𝓛.Nonempty) {u : Finset V → V → ℝ} (hu : ∀ C ∈ 𝓛, G.IsLeftPerronVector Q (u C))
    (huC : ∀ C ∈ 𝓛, ∀ R, u C R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) :
    {x : ℝ | ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.entropyRatePerCharge (P n) A s) atTop (𝓝 x)} =
      Set.Icc
        (𝓛.inf' hne fun C =>
          (∑ R, u C R * DerivationLaw.ruleEntropy G Q R) / ∑ R, u C R * G.chargePerNode A Q R)
        (𝓛.sup' hne fun C =>
          (∑ R, u C R * DerivationLaw.ruleEntropy G Q R) /
            ∑ R, u C R * G.chargePerNode A Q R) := by
  rw [← setOf_tendsto_inv_mulVec_div_expectedCharge_eq_Icc hprod hQp hQ hcrit h𝓛 hne hu huC hA
    (β := fun P => DerivationLaw.ruleEntropy G P) continuous_ruleEntropy
    fun P P' T h => by simp only [DerivationLaw.ruleEntropy, h]]
  ext x
  refine exists_congr fun P => and_congr_right fun hP => and_congr_right fun _ =>
    tendsto_congr fun n => ?_
  rw [entropyRatePerCharge_eq, derivationEntropy_eq_inv_mulVec (hP n).1 (hP n).2.2]

end Skeleton

end PricedGrammars

end
