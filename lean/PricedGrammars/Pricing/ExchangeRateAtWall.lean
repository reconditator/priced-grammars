/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.LastClassPerron
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Classical.NonnegMatrix.ResolventQuotientLimit
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.SafeTiltWall
import PricedGrammars.Pricing.WallAnyApproach

/-!
# The exchange rate between two charges at the wall

Let subcritical laws tend to a law `Q'` with a critical class. The expected charge from a start `s`
that reaches the class through productions of positive probability leaves every bound, at every
positive charge; the exchange rate, the quotient of two expected charges, need not. The expected
visits to the rules decide. Suppose that `Q'` has, up to a factor, only one left Perron vector `u`
that vanishes off the rules `s` reaches. Then the visits divided by their total tend to `u` divided
by its total, and the exchange rate tends to the quotient of the averages of the two charges per
node over `u`. The same holds for the entropy per unit of expected charge.

There is only one such vector when every critical class that `s` reaches leads to one and the same
critical class `C`, which is then the one critical class of height one that `s` reaches. The vector
vanishes at every rule that `C` does not reach, so the critical classes above `C` do not enter the
limit; and the limit does not depend on the approach.

## Main results

* `Skeleton.tendsto_discountedExpectedCharge_div` — the quotient of two expected charges at a share
  scale tends to the quotient of averages over the left eigenvector, if this vector is unique up to
  a factor, the average in the denominator is not zero, and the expected charge from the start at
  some charge leaves every bound along the approach.
* `Skeleton.tendsto_discountedExpectedCharge_div_of_last_class` — the same limit along proper laws
  and share scales tending to any `r`, when every class of radius `r` that the start reaches leads
  to one of them, which the start reaches through productions of positive probability.
* `Skeleton.exists_isLeftPerronVector_of_critical_class`,
  `Skeleton.exists_eq_mul_of_critical_class_heightOne` — where the mean matrix has radius one, a
  critical class carries a left Perron vector, unique up to a factor when every critical class the
  start reaches leads to that class.
* `Skeleton.reflTransGen_of_usedReaches`, `Skeleton.usedReaches_of_reflTransGen` — reaching through
  productions of positive probability is reaching in the grammar, and at a strictly positive law
  the two are the same.
* `Skeleton.tendsto_exchangeRate_of_critical_class_heightOne`,
  `Skeleton.tendsto_entropyRatePerCharge_of_critical_class_heightOne` — when every critical class
  the start reaches leads to one critical class, which it reaches through productions of positive
  probability, the exchange rate has a limit that is the same along every approach, and so has the
  entropy per unit of expected charge.

## Modeling decisions

* An approach is a family along a countably generated filter, or along any filter where the
  divergence is a hypothesis.
* The left Perron vector is `Skeleton.IsLeftPerronVector`; the limit is a quotient, so no
  normalisation is chosen. It is asked to vanish off the reach of the start.
* The reach of the start is read in the grammar, not in the limit law: a production whose
  probability tends to zero can still carry visits to a class that the limit law no longer reaches.
* The charge in the denominator is positive in the theorems that ask every class of radius `r`, or
  every critical class, within the reach of the start to lead to one of them; the charge in the
  numerator is any real charge.

## Scope

* The limit is proved where the left Perron vector that vanishes off the reach of the start is
  unique up to a factor. With two critical classes that do not lead to each other it can depend on
  the approach (`PathDependentWallWitness.exists_tendsto_exchangeRate_of_between`).
* The speed at which the quotient approaches its limit is not given.

## Tags

exchange rate, wall, left Perron vector, visits, entropy per unit of charge, critical class of
height one
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {ι : Type*} {l : Filter ι}

omit [DecidableEq V] in
/-- The charge per node is continuous in the charge and the law. -/
theorem tendsto_chargePerNode {γ Q : ι → G.ProdFun} {γ' Q' : G.ProdFun} (hγ : Tendsto γ l (𝓝 γ'))
    (hQ : Tendsto Q l (𝓝 Q')) :
    Tendsto (fun t => G.chargePerNode (γ t) (Q t)) l (𝓝 (G.chargePerNode γ' Q')) := by
  refine tendsto_pi_nhds.2 fun R => ?_
  simp only [chargePerNode_apply]
  exact tendsto_finsetSum _ fun p _ =>
    ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQ R) p).mul
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hγ R) p))

/-- If the expected charge from `s` at some charge and at share scales `σ t` leaves every bound, so
does the sum of the row of `s` of the resolvent `(σ t − M_{Q t})⁻¹`. Here the rows `Q t` are
nonnegative and tend to a limit, and each share scale `σ t` is above the radius of the mean matrix
of `Q t`. -/
theorem tendsto_sum_inv_atTop_of_discountedExpectedCharge {Q : ι → G.ProdFun} {σ : ι → ℝ}
    (hQ : ∀ᶠ t in l, ∀ R (p : G.Production R), 0 ≤ Q t R p)
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t) {Q' : G.ProdFun}
    (hQt : Tendsto Q l (𝓝 Q')) {γ : G.ProdFun} {s : V}
    (hdiv : Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (σ t) s) l atTop) :
    Tendsto (fun t => ∑ R, (σ t • (1 : Matrix V V ℝ) - G.meanMatrix (Q t))⁻¹ s R) l atTop := by
  set K : ℝ := ∑ R, |G.chargePerNode γ Q' R| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hbd : ∀ᶠ t in l, ∀ R, G.chargePerNode γ (Q t) R ≤ K := by
    refine eventually_all.2 fun R => ?_
    have h1 := tendsto_pi_nhds.1 (tendsto_chargePerNode (tendsto_const_nhds (x := γ)) hQt) R
    refine (h1.eventually_lt_const ?_).mono fun t ht => ht.le
    calc G.chargePerNode γ Q' R ≤ |G.chargePerNode γ Q' R| := le_abs_self _
      _ ≤ ∑ R, |G.chargePerNode γ Q' R| :=
        Finset.single_le_sum (f := fun R => |G.chargePerNode γ Q' R|)
          (fun R _ => abs_nonneg _) (Finset.mem_univ R)
      _ < K := lt_add_one _
  refine tendsto_atTop_mono' l ?_ (hdiv.atTop_div_const hK0)
  filter_upwards [hQ, hσ, hbd] with t h1 h2 h3
  rw [div_le_iff₀ hK0, discountedExpectedCharge_eq_inv_mulVec γ h1 h2, mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h3 R)
    (inv_smul_one_sub_nonneg (G.meanMatrix_nonneg h1) h2 s R)

omit [DecidableEq V] in
/-- The rules that a start reaches form a set that no mean matrix of nonnegative rows leaves. -/
theorem forwardClosed_meanMatrix_reach {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    (s : V) : (G.meanMatrix P).ForwardClosed
      {R | Relation.ReflTransGen (Condensation.Refs G) s R} := fun R hR S hRS => by
  obtain ⟨p, -, hm⟩ := (G.meanMatrix_pos_iff hP R S).1 hRS
  exact Relation.ReflTransGen.tail hR ⟨p, hm⟩

omit [DecidableEq V] in
/-- The rules reached from a set through productions of positive probability under nonnegative rows
form a set that the mean matrix of those rows does not leave. -/
theorem forwardClosed_meanMatrix_usedReaches {P : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (C : Set V) : (G.meanMatrix P).ForwardClosed
      {R | ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < P T q) T R} := by
  rintro R ⟨T, hT, hR⟩ S hRS
  obtain ⟨p, hp, hm⟩ := (G.meanMatrix_pos_iff hP R S).1 hRS
  exact ⟨T, hT, hR.step p hp hm⟩

omit [DecidableEq V] in
/-- A rule reached through a given set of productions is reached in the grammar. -/
theorem reflTransGen_of_usedReaches {used : ∀ T : V, G.Production T → Prop} {s R : V}
    (h : CountFlow.UsedReaches G used s R) :
    Relation.ReflTransGen (Condensation.Refs G) s R := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step _ q _ hm ih => exact ih.tail ⟨q, hm⟩

omit [DecidableEq V] in
/-- At a strictly positive law a rule reached in the grammar is reached through productions of
positive probability. -/
theorem usedReaches_of_reflTransGen {P : G.ProdFun} (hP : G.IsPositiveLaw P) {s R : V}
    (h : Relation.ReflTransGen (Condensation.Refs G) s R) :
    CountFlow.UsedReaches G (fun T q => 0 < P T q) s R := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | tail _ h ih => exact ih.step h.choose (hP _ _) h.choose_spec

/-- **The quotient of two expected charges at the wall.** Along nonnegative rows `Q t → Q'` and
share scales `σ t → r` above the radii of their mean matrices, let some expected charge from `s`
leave every bound, and let `u ≥ 0` be a nonzero left eigenvector of the limit's mean matrix at `r`
that spans the nonnegative ones vanishing off the rules `s` reaches. Then for charges `A`, `B` with
`Σ_R u(R)·d^A(R) ≠ 0` the quotient of the expected charges from `s` tends to
`Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)`, the charges per node read at the limit rows. -/
theorem tendsto_discountedExpectedCharge_div {Q : ι → G.ProdFun} {σ : ι → ℝ}
    (hQ : ∀ᶠ t in l, ∀ R (p : G.Production R), 0 ≤ Q t R p)
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t) {Q' : G.ProdFun} {r : ℝ}
    (hQt : Tendsto Q l (𝓝 Q')) (hσt : Tendsto σ l (𝓝 r)) {γ : G.ProdFun} {s : V}
    (hdiv : Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (σ t) s) l atTop) {u : V → ℝ}
    (hu0 : ∀ R, 0 ≤ u R) (hune : u ≠ 0)
    (huniq : ∀ w : V → ℝ, (∀ R, 0 ≤ w R) →
      (∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → w R = 0) →
      (∀ S, (w ᵥ* G.meanMatrix Q') S = r * w S) → ∃ c : ℝ, ∀ R, w R = c * u R)
    {A B : G.ProdFun} (hA : ∑ R, u R * G.chargePerNode A Q' R ≠ 0) :
    Tendsto (fun t => G.discountedExpectedCharge B (Q t) (σ t) s /
        G.discountedExpectedCharge A (Q t) (σ t) s) l
      (𝓝 ((∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  refine (tendsto_inv_smul_one_sub_mulVec_div hu0 hune huniq (i := s)
    (hQ.mono fun t ht => G.meanMatrix_nonneg ht) hσ
    ((G.continuous_meanMatrix.tendsto _).comp hQt) hσt
    (hQ.mono fun t ht => forwardClosed_meanMatrix_reach ht s) Relation.ReflTransGen.refl
    (tendsto_sum_inv_atTop_of_discountedExpectedCharge hQ hσ hQt hdiv)
    (tendsto_chargePerNode (tendsto_const_nhds (x := A)) hQt)
    (tendsto_chargePerNode (tendsto_const_nhds (x := B)) hQt) hA).congr' ?_
  filter_upwards [hQ, hσ] with t h1 h2
  rw [discountedExpectedCharge_eq_inv_mulVec _ h1 h2,
    discountedExpectedCharge_eq_inv_mulVec _ h1 h2]

/-- **Divergence along any approach.** Along proper laws tending to `Q'` and share scales above the
radii of their mean matrices tending to `r`, the expected charge from `s` at a positive charge
leaves every bound if `s` reaches, through productions of positive probability under `Q'`, a set on
which the limit's mean matrix has radius at least `r`. -/
theorem tendsto_discountedExpectedCharge_atTop_of_componentRadius [l.IsCountablyGenerated]
    {Q : ι → G.ProdFun} {σ : ι → ℝ} (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t) {Q' : G.ProdFun} {r : ℝ}
    (hQt : Tendsto Q l (𝓝 Q')) (hσt : Tendsto σ l (𝓝 r)) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {s : V} {C : Finset V}
    (hreach : ∀ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hC : r ≤ (G.meanMatrix Q').componentRadius C) :
    Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (σ t) s) l atTop := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (hQ.and hσ))
  have hx' : Tendsto (fun k => x (k + N)) atTop l := hx.comp (tendsto_add_atTop_nat N)
  have hQ' : G.IsProperLaw Q' := G.isClosed_setOf_isProperLaw.mem_of_tendsto (hQt.comp hx')
    (Eventually.of_forall fun k => (hN (k + N) (Nat.le_add_left _ _)).1)
  exact (tendsto_add_atTop_iff_nat N).1 (tendsto_discountedExpectedCharge_of_componentRadius
    (fun R p => (hγ R p).le) (fun k => (hN (k + N) (Nat.le_add_left _ _)).1.1)
    (fun k => (hN (k + N) (Nat.le_add_left _ _)).2) (hQt.comp hx') (hσt.comp hx')
    (G.chargePerNode_pos hγ hQ') hreach hC)

omit [DecidableEq V] in
/-- The average of a positive charge per node over a nonzero nonnegative vector is positive. Here
the charge per node is that of a positive charge under a proper law. -/
theorem sum_mul_chargePerNode_pos {A Q' : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hQ' : G.IsProperLaw Q') {u : V → ℝ} (hu0 : ∀ R, 0 ≤ u R) (hune : u ≠ 0) :
    0 < ∑ R, u R * G.chargePerNode A Q' R := by
  obtain ⟨R, hR⟩ := Function.ne_iff.1 hune
  exact Finset.sum_pos' (fun R _ => mul_nonneg (hu0 R) (G.chargePerNode_pos hA hQ' R).le)
    ⟨R, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hu0 R) (Ne.symm hR))
      (G.chargePerNode_pos hA hQ' R)⟩

/-- **A critical class carries a left Perron vector.** Let nonnegative rows have a mean matrix of
radius one, attained on a set `C` of rules. Some left Perron vector vanishes at every rule that `C`
does not reach through productions of positive probability. -/
theorem exists_isLeftPerronVector_of_critical_class {Q' : G.ProdFun}
    (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p) (hρ : (G.meanMatrix Q').realRadius = 1)
    {C : Finset V} (hC : (G.meanMatrix Q').componentRadius C = 1) :
    ∃ u : V → ℝ, G.IsLeftPerronVector Q' u ∧ ∀ R, u R ≠ 0 →
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) T R := by
  obtain ⟨u, hu, huS, hur⟩ := exists_mem_stdSimplex_vecMul_eq_of_forwardClosed
    (G.meanMatrix_nonneg hQ') (forwardClosed_meanMatrix_usedReaches hQ' (C : Set V)) (C := C)
    (fun T hT => ⟨T, hT, CountFlow.UsedReaches.refl⟩) (hρ ▸ one_pos) (hC.trans hρ.symm)
  refine ⟨u, ⟨hu.1, fun h0 => ?_, funext hur⟩, fun R hR => by_contra fun h => hR (huS R h)⟩
  have h1 := hu.2
  simp [h0] at h1

/-- **The limit of the scales is the radius of the limit.** Let share scales above the radii of the
mean matrices of rows `Q t → Q'` tend to `r`, and let some set have radius `r` under `Q'`. Then the
mean matrix of `Q'` has radius `r`. Here the rows of `Q'` are nonnegative. -/
theorem realRadius_eq_of_tendsto [l.IsCountablyGenerated] [l.NeBot] {Q : ι → G.ProdFun} {σ : ι → ℝ}
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t) {Q' : G.ProdFun} {r : ℝ}
    (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p) (hQt : Tendsto Q l (𝓝 Q'))
    (hσt : Tendsto σ l (𝓝 r)) {C : Finset V} (hC : (G.meanMatrix Q').componentRadius C = r) :
    (G.meanMatrix Q').realRadius = r := by
  refine le_antisymm ?_ (hC ▸ componentRadius_le_realRadius (G.meanMatrix_nonneg hQ') C)
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty, ← hC]; exact realRadius_nonneg _
  obtain ⟨x, hx⟩ := l.exists_seq_tendsto
  have hM := (G.continuous_meanMatrix.tendsto _).comp (hQt.comp hx)
  exact le_of_tendsto_of_tendsto (tendsto_toReal_spectralRadius_of_tendsto_entries fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM i) j) (hσt.comp hx)
    ((hx.eventually hσ).mono fun k hk => hk.le)

/-- **A limit of subcritical laws has radius one if it has a critical class**: here, a set of rules
on which its mean matrix has radius one. Here the rows of the limit are nonnegative. -/
theorem realRadius_eq_one_of_tendsto [l.IsCountablyGenerated] [l.NeBot] {Q : ι → G.ProdFun}
    (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t)) {Q' : G.ProdFun}
    (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p) (hQt : Tendsto Q l (𝓝 Q')) {C : Finset V}
    (hC : (G.meanMatrix Q').componentRadius C = 1) : (G.meanMatrix Q').realRadius = 1 :=
  realRadius_eq_of_tendsto (σ := fun _ => 1)
    (hsub.mono fun _ ht => (realRadius_lt_one_iff _).2 ht) hQ' hQt tendsto_const_nhds hC

/-- A start that reaches one rule of a class through productions of positive probability reaches all
of them. Here the class is one of the mean matrix of rows `Q'`, which are nonnegative. -/
theorem usedReaches_of_mem_isClass {Q' : G.ProdFun}
    (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p) {C : Set V} (hCl : (G.meanMatrix Q').IsClass C)
    {s : V} (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T) :
    ∀ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T := fun T hT => by
  obtain ⟨T₀, hT₀, h0⟩ := hsC
  obtain ⟨s', rfl, h1⟩ := hCl.subset_of_forwardClosed (G.meanMatrix_nonneg hQ')
    (forwardClosed_meanMatrix_usedReaches hQ' {s}) hT₀ ⟨s, rfl, h0⟩ hT
  exact h1

section LastClass

variable {Q' : G.ProdFun} {C : Finset V} {s : V}

/-- **With one critical class of height one the left Perron vector is unique up to a factor.** Let
the mean matrix of nonnegative rows have radius one, and let `C` be a critical class to which every
critical class within the reach of `s` has a path. Any two left Perron vectors that vanish off the
reach of `s` are proportional. -/
theorem exists_eq_mul_of_critical_class_heightOne (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p)
    (hρ : (G.meanMatrix Q').realRadius = 1) (hCl : (G.meanMatrix Q').IsClass C)
    (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hlast : ∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
      (∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) s T) →
      ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {w : V → ℝ}
    (hw0 : ∀ R, 0 ≤ w R) (hws : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → w R = 0)
    (hwr : ∀ S, (w ᵥ* G.meanMatrix Q') S = 1 * w S) : ∃ c : ℝ, ∀ R, w R = c * u R := by
  have hM := G.meanMatrix_nonneg hQ'
  refine exists_eq_mul_of_forall_isClass_reachable hM hCl hC
    (forwardClosed_meanMatrix_reach hQ' s) (fun K hK hKr hKS => ?_) hu.1 hu.2.1 hus
    (fun S => ?_) w hw0 hws hwr
  · obtain ⟨T, hT⟩ := hK.nonempty
    exact hlast K hK (le_antisymm (hρ ▸ componentRadius_le_realRadius hM K) hKr)
      ⟨T, Finset.mem_coe.1 hT, hKS hT⟩
  · rw [hu.2.2, hρ, one_smul, one_mul]

variable [l.IsCountablyGenerated]

/-- **The exchange rate at a moving share scale.** Proper laws `Q t → Q'` and share scales `σ t → r`
above the radii of their mean matrices; `C` a class of the limit of radius `r` that `s` reaches
through productions of positive probability, and to which every class of radius `r` within the reach
of `s` has a path. The quotient of the expected charges at the scale tends to the quotient of the
averages over the left eigenvector `u` at `r` that vanishes off the reach of `s`. Here the quotient
is that of the expected charge at a charge `B` over the one at a positive charge `A`, and `u` is
nonnegative and nonzero. -/
theorem tendsto_discountedExpectedCharge_div_of_last_class {Q : ι → G.ProdFun} {σ : ι → ℝ}
    {r : ℝ}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t))
    (hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < σ t)
    (hQt : Tendsto Q l (𝓝 Q')) (hσt : Tendsto σ l (𝓝 r))
    (hCl : (G.meanMatrix Q').IsClass C) (hC : (G.meanMatrix Q').componentRadius C = r)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = r →
      (∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) s T) →
      ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu0 : ∀ R, 0 ≤ u R) (hune : u ≠ 0)
    (hur : ∀ S, (u ᵥ* G.meanMatrix Q') S = r * u S)
    (hus : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    Tendsto (fun t => G.discountedExpectedCharge B (Q t) (σ t) s /
        G.discountedExpectedCharge A (Q t) (σ t) s) l
      (𝓝 ((∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hQ' := G.isClosed_setOf_isProperLaw.mem_of_tendsto hQt hQ
  have hM := G.meanMatrix_nonneg hQ'.1
  refine tendsto_discountedExpectedCharge_div (hQ.mono fun t ht => ht.1) hσ hQt hσt
    (tendsto_discountedExpectedCharge_atTop_of_componentRadius hQ hσ hQt hσt hA
      (usedReaches_of_mem_isClass hQ'.1 hCl hsC) hC.ge)
    hu0 hune (fun w hw0 hws hwr => ?_) (sum_mul_chargePerNode_pos hA hQ' hu0 hune).ne'
  refine exists_eq_mul_of_forall_isClass_reachable hM hCl hC
    (forwardClosed_meanMatrix_reach hQ'.1 s) (fun K hK hKr hKS => ?_) hu0 hune hus hur w hw0 hws hwr
  obtain ⟨T, hT⟩ := hK.nonempty
  have hρ := realRadius_eq_of_tendsto hσ hQ'.1 hQt hσt hC
  exact hlast K hK (le_antisymm (hρ ▸ componentRadius_le_realRadius hM K) hKr)
    ⟨T, Finset.mem_coe.1 hT, hKS hT⟩

/-- **Readings per unit of charge at the wall.** The common form of the two limits below. For
vectors `β t → b`, one value for each rule, the reading from `s` is `((1 − M_{Q t})⁻¹ β t)(s)`, the
sum of `β t` over the expected visits; its quotient by the expected charge tends to
`Σ_R u(R)·b(R) / Σ_R u(R)·d^A(R)`. Here `Q t` are proper subcritical laws tending to `Q'`, `C` is a
critical class of `Q'` that `s` reaches through productions of positive probability and to which
every critical class within the reach of `s` has a path, `u` is a left Perron vector that vanishes
off the reach of `s`, and `A` is a positive charge. -/
theorem tendsto_inv_mulVec_div_expectedCharge_of_critical_class_heightOne {Q : ι → G.ProdFun}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t)) (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t))
    (hQt : Tendsto Q l (𝓝 Q')) (hCl : (G.meanMatrix Q').IsClass C)
    (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
      (∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) s T) →
      ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) {β : ι → V → ℝ} {b : V → ℝ} (hβ : Tendsto β l (𝓝 b)) :
    Tendsto (fun t => ((1 - G.meanMatrix (Q t))⁻¹ *ᵥ β t) s / G.expectedCharge A (Q t) s) l
      (𝓝 ((∑ R, u R * b R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hQ' := G.isClosed_setOf_isProperLaw.mem_of_tendsto hQt hQ
  have hρ := realRadius_eq_one_of_tendsto hsub hQ'.1 hQt hC
  have hσ : ∀ᶠ t in l, (G.meanMatrix (Q t)).realRadius < 1 :=
    hsub.mono fun t ht => (realRadius_lt_one_iff _).2 ht
  have hnn : ∀ᶠ t in l, ∀ R (p : G.Production R), 0 ≤ Q t R p := hQ.mono fun t ht => ht.1
  have hreach := usedReaches_of_mem_isClass hQ'.1 hCl hsC
  have hdiv := tendsto_discountedExpectedCharge_atTop_of_componentRadius (σ := fun _ => 1) hQ hσ
    hQt tendsto_const_nhds hA hreach hC.ge
  refine (tendsto_inv_smul_one_sub_mulVec_div hu.1 hu.2.1
    (fun w hw0 hws hwr => exists_eq_mul_of_critical_class_heightOne hQ'.1 hρ hCl hC hlast hu hus
      hw0 hws
      hwr) (i := s)
    (hnn.mono fun t ht => G.meanMatrix_nonneg ht) hσ
    ((G.continuous_meanMatrix.tendsto _).comp hQt) tendsto_const_nhds
    (hnn.mono fun t ht => forwardClosed_meanMatrix_reach ht s) Relation.ReflTransGen.refl
    (tendsto_sum_inv_atTop_of_discountedExpectedCharge hnn hσ hQt hdiv)
    (tendsto_chargePerNode (tendsto_const_nhds (x := A)) hQt) hβ
    (sum_mul_chargePerNode_pos hA hQ' hu.1 hu.2.1).ne').congr' ?_
  filter_upwards [hsub] with t h2
  rw [CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec h2, one_smul]

/-- **With one critical class of height one the exchange rate has a limit at the wall.** Let proper
subcritical laws `Q t` tend to `Q'`, let `C` be a critical class of `Q'` that `s` reaches through
productions of positive probability, and let every critical class within the reach of `s` have a
path to `C`. Critical classes above `C`, one above another, are allowed. For the left Perron vector
`u` that vanishes off the reach of `s`, the exchange rate from a positive charge `A` to a charge `B`
tends to `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)`, whatever the approach. -/
theorem tendsto_exchangeRate_of_critical_class_heightOne {Q : ι → G.ProdFun}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t)) (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t))
    (hQt : Tendsto Q l (𝓝 Q')) (hCl : (G.meanMatrix Q').IsClass C)
    (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
      (∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) s T) →
      ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    Tendsto (fun t => G.exchangeRate (Q t) A B s) l
      (𝓝 ((∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  refine (tendsto_inv_mulVec_div_expectedCharge_of_critical_class_heightOne hQ hsub hQt hCl hC
    hsC hlast
    hu hus hA (tendsto_chargePerNode (tendsto_const_nhds (x := B)) hQt)).congr' ?_
  filter_upwards [hsub] with t h2
  rw [exchangeRate_eq, CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec h2 B]

/-- The derivation entropy of a proper subcritical law `P` is `(1 − M_P)⁻¹ H`, with `H(R)` the
entropy of the row of `R`. -/
theorem derivationEntropy_eq_inv_mulVec {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) : G.derivationEntropy P s =
      ((1 - G.meanMatrix P)⁻¹ *ᵥ DerivationLaw.ruleEntropy G P) s := by
  have h4 : G.chargePerNode (fun R p => -Real.log (P R p)) P =
      DerivationLaw.ruleEntropy G P := by
    funext R
    rw [chargePerNode_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.negMulLog]
    ring
  rw [EmphasisGradient.derivationEntropy_eq_expectedCharge_neg_log hP hsub,
    CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec hsub, h4]

/-- **With one critical class of height one the entropy per unit of expected charge has a limit at
the wall**: in the setting of `Skeleton.tendsto_exchangeRate_of_critical_class_heightOne` it tends
to `Σ_R u(R)·H(R) / Σ_R u(R)·d^A(R)`, with `H(R)` the entropy of the row of `R` under the limit law.
Here `Q t` are proper subcritical laws tending to `Q'`, `C` is a critical class of `Q'` that `s`
reaches through productions of positive probability and to which every critical class within the
reach of `s` has a path, `u` is a left Perron vector that vanishes off the reach of `s`, and `A` is
a positive charge.
-/
theorem tendsto_entropyRatePerCharge_of_critical_class_heightOne {Q : ι → G.ProdFun}
    (hQ : ∀ᶠ t in l, G.IsProperLaw (Q t)) (hsub : ∀ᶠ t in l, G.IsSubcriticalLaw (Q t))
    (hQt : Tendsto Q l (𝓝 Q')) (hCl : (G.meanMatrix Q').IsClass C)
    (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ K : Finset V, (G.meanMatrix Q').IsClass K → (G.meanMatrix Q').componentRadius K = 1 →
      (∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) s T) →
      ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬ Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) :
    Tendsto (fun t => G.entropyRatePerCharge (Q t) A s) l
      (𝓝 ((∑ R, u R * DerivationLaw.ruleEntropy G Q' R) /
        ∑ R, u R * G.chargePerNode A Q' R)) := by
  refine (tendsto_inv_mulVec_div_expectedCharge_of_critical_class_heightOne hQ hsub hQt hCl hC
    hsC hlast
    hu hus hA ((continuous_ruleEntropy.tendsto Q').comp hQt)).congr' ?_
  filter_upwards [hQ, hsub] with t h1 h2
  rw [entropyRatePerCharge_eq, derivationEntropy_eq_inv_mulVec h1 h2]
  rfl

end LastClass

end Skeleton

end PricedGrammars

end
