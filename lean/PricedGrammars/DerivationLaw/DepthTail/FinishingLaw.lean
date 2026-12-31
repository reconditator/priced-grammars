/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeCutAtDepth
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursion
import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursionUnique
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The law of the derivations that finish, as a law on a grammar

Under a proper law `Q` a derivation from `R` finishes with probability `q_R`, possibly less than
one. The rows conditioned on finishing, `Q(p|R) Π_S q_S ^ c_p(S) / q_R`, are a law at the rules
with `q_R > 0` and are zero at the rules that never finish. This module gives every rule one more
production, without references, and lets the rules that never finish apply it: the result is a
proper law, on a skeleton with the same rules, all of whose derivations finish. The finite
derivations of the given skeleton are derivations of the new one, with the same height, the same
generations and the same cuts, and at a rule with `q_R > 0` their probability under the new law is
`Q(τ) / q_R`, with total one. A theorem on laws all of whose derivations finish so becomes a theorem
on every proper law, read on its finite derivations.

## Main definitions

* `withStop` — the skeleton with one production without references added at every rule.
* `finishingLaw` — the law of the finite derivations, on that skeleton.
* `finishingSystem` — its offspring system, on the rules of the given skeleton.
* `Derivation.withStop`, `CutDerivation.withStop` — a derivation, and a cut derivation, read on the
  new skeleton.
* `finiteDerivationMeasure` — the measure on the finite derivations from a rule that gives
  each its probability; its total mass is `q_R`.

## Main results

* `isProperLaw_finishingLaw`, `mass_finishingLaw` — the law is proper and every derivation finishes.
* `tsum_ite_finishingLaw` — at a rule with `q_R > 0` the probability of an event under the new law
  is that of the event on the finite derivations, over `q_R`.
* `map_cond_finishingLaw` — at a rule with `q_R > 0` the conditional law of a reading, given an
  event, is the same for the new law and for the finite derivations under `Q`.
* `meanMatrix_finishingLaw` — the mean matrix is that of the rows conditioned on finishing.
* `isCriticalClass_extinctionDualRows_iff`, `ruleHeight_extinctionDualRows` — the critical classes
  of this matrix are the critical classes of `M_Q` whose rules finish with probability one, and the
  critical height of a rule is its height along them.
* `evalReal_conditionedSystem` — the conditioned system of `Q` is the same system, read on the pairs
  over the one residue modulo `1`.

## Modeling decisions

* The added production has no references and surcharge zero; the law gives it probability one at a
  rule with `q_R = 0` and zero elsewhere.
* The finite derivations from `R` are the type `G.Derivation R`; a run that does not finish is not
  an element of it, and "given that the derivation finishes" is conditioning the measure
  `finiteDerivationMeasure`, whose total mass is `q_R`.

## Scope

* Finite skeletons and proper laws. No hypothesis on the finishing probabilities, the mean matrix or
  its radius.

## Tags

finishing probability, conditioned law, extinction-dual rows, offspring system, critical height
-/

@[expose] public section

open MeasureTheory PricedGrammars.DepthTail
open scoped ProbabilityTheory ENNReal

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- Reachability is unchanged when a matrix is read on the pairs over the one residue modulo `1`. -/
theorem reachable_submatrix_fst_iff {x y : V × ZMod 1} :
    (M.submatrix Prod.fst Prod.fst).Reachable x y ↔ M.Reachable x.1 y.1 := by
  have h : ∀ k : ℕ, (M.submatrix Prod.fst Prod.fst : Matrix (V × ZMod 1) (V × ZMod 1) ℝ) ^ k =
      (M ^ k).submatrix Prod.fst Prod.fst := fun k =>
    (map_pow (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.prodUnique V (ZMod 1)).symm) M k).symm
  simp only [Matrix.Reachable, h, Matrix.submatrix_apply]

/-- Critical classes are unchanged when a matrix is read on the pairs over the one residue modulo
`1`. -/
theorem isCriticalClass_submatrix_fst_iff {C : Set V} :
    IsCriticalClass (M.submatrix Prod.fst Prod.fst : Matrix (V × ZMod 1) (V × ZMod 1) ℝ)
      (Prod.fst ⁻¹' C) ↔ IsCriticalClass M C := by
  refine and_congr ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩ ?_
  · obtain ⟨p, hp⟩ := h.nonempty
    exact ⟨p.1, hp⟩
  · exact fun R hR S hS => reachable_submatrix_fst_iff.1 (h.connected (R, 0) hR (S, 0) hS)
  · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
    exact h.maximal (v, 0) ⟨(c, 0), hc, reachable_submatrix_fst_iff.2 hvc⟩
      ⟨(c', 0), hc', reachable_submatrix_fst_iff.2 hcv⟩
  · obtain ⟨c, hc⟩ := h.nonempty
    exact ⟨(c, 0), hc⟩
  · exact fun p hp p' hp' => reachable_submatrix_fst_iff.2 (h.connected p.1 hp p'.1 hp')
  · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
    exact h.maximal v.1 ⟨c.1, hc, reachable_submatrix_fst_iff.1 hvc⟩
      ⟨c'.1, hc', reachable_submatrix_fst_iff.1 hcv⟩
  · have hb : Matrix.blockOn (M.submatrix Prod.fst Prod.fst : Matrix (V × ZMod 1) (V × ZMod 1) ℝ)
        (Prod.fst ⁻¹' C) = (Matrix.blockOn M C).submatrix Prod.fst Prod.fst := by
      ext x y
      simp only [Matrix.blockOn, Matrix.of_apply, Matrix.submatrix_apply]
      rfl
    rw [hb]
    have h2 : ((Matrix.blockOn M C).submatrix Prod.fst Prod.fst :
        Matrix (V × ZMod 1) (V × ZMod 1) ℝ).map Complex.ofReal =
        Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodUnique V (ZMod 1)).symm ((Matrix.blockOn M C).map
          Complex.ofReal) := rfl
    rw [h2, spectralRadius, spectralRadius, AlgEquiv.spectrum_eq]

/-- The height of a critical class is unchanged when a matrix is read on the pairs over the
one residue modulo `1`. -/
theorem classHeight_submatrix_fst (C : Set V) :
    classHeight (M.submatrix Prod.fst Prod.fst : Matrix (V × ZMod 1) (V × ZMod 1) ℝ)
      (Prod.fst ⁻¹' C) = classHeight M C := by
  have hinj : Function.Injective fun E : Set V => (Prod.fst ⁻¹' E : Set (V × ZMod 1)) :=
    Set.preimage_injective.2 fun R => ⟨(R, 0), rfl⟩
  have habove : ∀ E E' : Set V, ClassAbove (M.submatrix Prod.fst Prod.fst :
      Matrix (V × ZMod 1) (V × ZMod 1) ℝ) (Prod.fst ⁻¹' E) (Prod.fst ⁻¹' E') ↔
      ClassAbove M E E' := fun E E' => by
    refine and_congr hinj.ne_iff ⟨?_, ?_⟩
    · rintro ⟨c, hc, c', hc', h⟩
      exact ⟨c.1, hc, c'.1, hc', reachable_submatrix_fst_iff.1 h⟩
    · rintro ⟨c, hc, c', hc', h⟩
      exact ⟨(c, 0), hc, (c', 0), hc', reachable_submatrix_fst_iff.2 h⟩
  refine congrArg sSup (Set.ext fun ℓ => ⟨?_, ?_⟩)
  · rintro ⟨c, h0, hc, hs⟩
    choose d hd using fun i => Set.exists_eq_preimage_fst_zmod_one (c i)
    obtain rfl : c = fun i => Prod.fst ⁻¹' d i := funext hd
    exact ⟨d, hinj h0, fun i hi => isCriticalClass_submatrix_fst_iff.1 (hc i hi),
      fun i hi => (habove _ _).1 (hs i hi)⟩
  · rintro ⟨c, h0, hc, hs⟩
    exact ⟨fun i => Prod.fst ⁻¹' c i, congrArg _ h0,
      fun i hi => isCriticalClass_submatrix_fst_iff.2 (hc i hi),
      fun i hi => (habove _ _).2 (hs i hi)⟩

/-- The critical height of a rule is unchanged when a matrix is read on the pairs over the
one residue modulo `1`. -/
theorem ruleHeight_submatrix_fst (x : V × ZMod 1) :
    ruleHeight (M.submatrix Prod.fst Prod.fst) x = ruleHeight M x.1 := by
  classical
  refine sup_classHeight_preimage_fst (fun C => ?_) fun C _ =>
    classHeight_submatrix_fst C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCriticalClass_submatrix_fst_iff]
  refine and_congr_right fun _ => or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c.1, hc, reachable_submatrix_fst_iff.1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨(c, 0), hc, reachable_submatrix_fst_iff.2 h⟩

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V]

/-- **The skeleton with a stop**: every rule receives one more production, without references. -/
@[reducible] def withStop (G : Skeleton V) : Skeleton V where
  Production R := Option (G.Production R)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R
    | none => fun _ => 0
    | some p => G.mult R p
  cost R
    | none => 0
    | some p => G.cost R p
  cost_nonneg R
    | none => le_rfl
    | some p => G.cost_nonneg R p

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

open scoped Classical in
/-- **The law of the finite derivations** of `Q`: the rows conditioned on finishing at the rules
that finish with positive probability; a rule that never finishes stops. -/
noncomputable def finishingLaw (G : Skeleton V) (Q : G.ProdFun) : G.withStop.ProdFun := fun R =>
  fun
    | none => if G.extinctionVector Q R = 0 then 1 else 0
    | some p => G.extinctionDualRows Q R p

/-- A derivation read on the skeleton with a stop: the same productions. -/
def Derivation.withStop : ∀ {R : V}, G.Derivation R → G.withStop.Derivation R
  | _, .node p ch => .node (G := G.withStop) (some p) fun S i => (ch S i).withStop

/-- A cut derivation read on the skeleton with a stop: the same productions. -/
def CutDerivation.withStop : ∀ {k : ℕ} {R : V}, G.CutDerivation k R → G.withStop.CutDerivation k R
  | _, _, .pending => .pending
  | _, _, .node p ch => .node (G := G.withStop) (some p) fun S i => (ch S i).withStop

/-- Different derivations are read as different derivations. -/
theorem Derivation.withStop_injective :
    ∀ {R : V}, Function.Injective (Derivation.withStop (G := G) (R := R))
  | R, .node p ch, .node p' ch', h => by
    simp only [Derivation.withStop, Derivation.node.injEq, Option.some.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := eq_of_heq h
    exact congrArg _ (funext fun S => funext fun i =>
      Derivation.withStop_injective (congrFun (congrFun h' S) i))

/-- Different cut derivations are read as different cut derivations. -/
theorem CutDerivation.withStop_injective :
    ∀ {k : ℕ} {R : V}, Function.Injective (CutDerivation.withStop (G := G) (k := k) (R := R))
  | _, _, .pending, .pending, _ => rfl
  | _, R, .node p ch, .node p' ch', h => by
    simp only [CutDerivation.withStop, CutDerivation.node.injEq, Option.some.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := eq_of_heq h
    exact congrArg _ (funext fun S => funext fun i =>
      CutDerivation.withStop_injective (congrFun (congrFun h' S) i))

/-- The height is unchanged. -/
theorem Derivation.height_withStop :
    ∀ {R : V} (τ : G.Derivation R), DerivationLaw.height τ.withStop = DerivationLaw.height τ
  | _, .node _ ch => congrArg (1 + ·) (Finset.sup_congr rfl fun c _ =>
      Derivation.height_withStop (ch c.1 c.2))

/-- The generations are unchanged. -/
theorem Derivation.derivCensus_withStop [DecidableEq V] :
    ∀ {R : V} (τ : G.Derivation R) (n : ℕ),
      DerivationLaw.derivCensus τ.withStop n = DerivationLaw.derivCensus τ n
  | _, .node _ _, 0 => rfl
  | _, .node _ ch, n + 1 => Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
      Derivation.derivCensus_withStop (ch S i) n

/-- The cut at height `k` is the same cut. -/
theorem Derivation.cutAtHeight_withStop :
    ∀ (k : ℕ) {R : V} (τ : G.Derivation R),
      τ.withStop.cutAtHeight k = (τ.cutAtHeight k).withStop
  | 0, _, .node _ _ => rfl
  | k + 1, _, .node p ch => by
    simp only [Derivation.withStop, Derivation.cutAtHeight, CutDerivation.withStop]
    exact congrArg _ (funext fun S => funext fun i => Derivation.cutAtHeight_withStop k (ch S i))

/-- A cut derivation has the same labels at the cut when it is read on the skeleton with a stop. -/
theorem CutDerivation.bottomCensus_withStop [DecidableEq V] :
    ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R), c.withStop.bottomCensus = c.bottomCensus
  | _, _, .pending => rfl
  | _, _, .node _ ch => Finset.sum_congr rfl fun c _ =>
      CutDerivation.bottomCensus_withStop (ch c.1 c.2)

/-- The probability of a derivation under the law of the finite derivations is its probability under
the rows conditioned on finishing. -/
theorem Derivation.prob_withStop (Q : G.ProdFun) :
    ∀ {R : V} (τ : G.Derivation R),
      τ.withStop.prob (G.finishingLaw Q) = τ.prob (G.extinctionDualRows Q)
  | R, .node p ch => by
    simp only [Derivation.withStop]
    rw [Derivation.prob_node, Derivation.prob_node]
    exact congrArg (G.extinctionDualRows Q R p * ·) (Finset.prod_congr rfl fun c _ =>
      Derivation.prob_withStop Q (ch c.1 c.2))

/-- The probability of a cut derivation under the law of the finite derivations is its probability
under the rows conditioned on finishing. -/
theorem CutDerivation.prob_withStop (Q : G.ProdFun) :
    ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R),
      c.withStop.prob (G.finishingLaw Q) = c.prob (G.extinctionDualRows Q)
  | _, _, .pending => rfl
  | _, R, .node p ch => congrArg (G.extinctionDualRows Q R p * ·) (Finset.prod_congr rfl fun c _ =>
      CutDerivation.prob_withStop Q (ch c.1 c.2))

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The law of the finite derivations is proper.** Here `Q` is a proper law. -/
theorem isProperLaw_finishingLaw (hQ : G.IsProperLaw Q) :
    G.withStop.IsProperLaw (G.finishingLaw Q) := by
  classical
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · match p with
    | none =>
      simp only [finishingLaw]
      split_ifs <;> norm_num
    | some p => exact extinctionDualRows_nonneg hQ R p
  · refine (Fintype.sum_option (α := G.Production R) (G.finishingLaw Q R)).trans ?_
    simp only [finishingLaw]
    by_cases hR : G.extinctionVector Q R = 0
    · simp [hR]
    · rw [if_neg hR, zero_add, sum_extinctionDualRows hQ
        ((extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' hR)]

/-- The mass of a finite derivation under the law of the finite derivations is its mass under `Q`
over the finishing probability of its root. Here `Q` is a proper law and the root finishes with
positive probability. -/
theorem derivMass_withStop (hQ : G.IsProperLaw Q) {R : V} (hR : 0 < G.extinctionVector Q R)
    (τ : G.Derivation R) :
    DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ.withStop =
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ / ENNReal.ofReal (G.extinctionVector Q R) := by
  rw [weight_rowsLaw, weight_rowsLaw, Derivation.prob_withStop,
    prob_extinctionDualRows hQ, ENNReal.ofReal_div_of_pos hR]

/-- The finite derivations carry all the mass of the law of the finite derivations. Here `Q` is a
proper law and the root finishes with positive probability. -/
theorem tsum_derivMass_withStop (hQ : G.IsProperLaw Q) {R : V} (hR : 0 < G.extinctionVector Q R) :
    ∑' τ : G.Derivation R,
      DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ.withStop =
        1 := by
  simp only [derivMass_withStop hQ hR, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have h : ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ =
      ENNReal.ofReal (G.extinctionVector Q R) := by
    simp only [weight_rowsLaw]
    exact tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R
  rw [h, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top]

/-- **Every derivation finishes** under the law of the finite derivations. Here `Q` is a proper law.
-/
theorem mass_finishingLaw (hQ : G.IsProperLaw Q) (R : V) :
    DerivationLaw.mass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) R = 1 := by
  classical
  refine le_antisymm (DerivationLaw.mass_le_one _ R) ?_
  by_cases hR : G.extinctionVector Q R = 0
  · refine le_trans (le_of_eq ?_) (ENNReal.le_tsum
      (Derivation.node (G := G.withStop) (R := R) none fun _ i => i.elim0))
    rw [weight_rowsLaw, Derivation.prob_node]
    have : IsEmpty (Σ S : V, Fin (G.withStop.mult R none S)) := ⟨fun c => c.2.elim0⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [finishingLaw, if_pos hR, ENNReal.ofReal_one]
  · rw [← tsum_derivMass_withStop hQ
      ((extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' hR)]
    exact ENNReal.tsum_comp_le_tsum_of_injective Derivation.withStop_injective _

/-- From a rule that may finish, a derivation that uses an added production has mass zero under the
law of the finite derivations. Here `Q` is a proper law. -/
theorem derivMass_eq_zero_of_notMem_range_withStop (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) {τ : G.withStop.Derivation R}
    (hτ : τ ∉ Set.range (Derivation.withStop (G := G))) :
    DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ = 0 := by
  set f := DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) (R := R)
  have h1 : ∑' x : Set.range (Derivation.withStop (G := G) (R := R)), f x = 1 := by
    rw [tsum_range f Derivation.withStop_injective]
    exact tsum_derivMass_withStop hQ hR
  have h2 : ∑' x : Set.range (Derivation.withStop (G := G) (R := R)), f x +
      ∑' x : ↥(Set.range (Derivation.withStop (G := G) (R := R)))ᶜ, f x = 1 :=
    (ENNReal.summable.tsum_add_tsum_compl ENNReal.summable).trans (mass_finishingLaw hQ R)
  rw [h1] at h2
  have h3 : ∑' x : ↥(Set.range (Derivation.withStop (G := G) (R := R)))ᶜ, f x = 0 := by
    have h4 : (1 : ℝ≥0∞) + ∑' x : ↥(Set.range (Derivation.withStop (G := G) (R := R)))ᶜ, f x =
        1 + 0 := by rw [h2, add_zero]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
  exact ENNReal.tsum_eq_zero.1 h3 ⟨τ, hτ⟩

/-- **The probability of an event under the law of the finite derivations** is the mass of the
finite derivations in the event under `Q`, over the finishing probability of the root. Here `Q` is a
proper law and the root finishes with positive probability. -/
theorem tsum_ite_finishingLaw (hQ : G.IsProperLaw Q) {R : V} (hR : 0 < G.extinctionVector Q R)
    (P : G.withStop.Derivation R → Prop) [DecidablePred P]
    [∀ τ : G.Derivation R, Decidable (P τ.withStop)] :
    ∑' τ : G.withStop.Derivation R, (if P τ then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ else 0) =
      (∑' τ : G.Derivation R, if P τ.withStop then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) /
          ENNReal.ofReal (G.extinctionVector Q R) := by
  rw [← Derivation.withStop_injective.tsum_eq (f := fun τ : G.withStop.Derivation R => if P τ then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ else 0)
      (fun τ hτ => by
        by_contra h
        refine hτ ?_
        simp only [derivMass_eq_zero_of_notMem_range_withStop hQ hR h, ite_self]),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  split_ifs
  · rw [derivMass_withStop hQ hR, div_eq_mul_inv]
  · rw [zero_mul]

/-! ### The measure on the finite derivations -/

/-- **The finite derivations from `R` under `Q`**: the measure that gives every finite derivation
its probability. Its total mass is the finishing probability `q_R`. Here `Q` is a proper law. -/
noncomputable def finiteDerivationMeasure (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (R : V) : Measure (G.Derivation R) :=
  Measure.sum fun τ : G.Derivation R => DerivationLaw.derivMass (G.rowsLaw Q hQ) τ •
    Measure.dirac τ

open scoped Classical in
/-- The mass of an event on the finite derivations. Here `Q` is a proper law. -/
theorem finiteDerivationMeasure_apply (hQ : G.IsProperLaw Q) {R : V} (s : Set (G.Derivation R)) :
    G.finiteDerivationMeasure Q hQ R s =
      ∑' τ : G.Derivation R, if τ ∈ s then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0 := by
  rw [finiteDerivationMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun τ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul,
    Set.indicator_apply]
  split_ifs <;> simp

/-- The total mass of the finite derivations from `R` is the finishing probability `q_R`. Here `Q`
is a proper law. -/
theorem finiteDerivationMeasure_univ (hQ : G.IsProperLaw Q) (R : V) :
    G.finiteDerivationMeasure Q hQ R Set.univ = ENNReal.ofReal (G.extinctionVector Q R) := by
  classical
  rw [finiteDerivationMeasure_apply]
  simp only [Set.mem_univ, if_true, weight_rowsLaw]
  exact tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R

/-- Where every derivation finishes the measure on the finite derivations is the derivation law.
Here `Q` is a proper law. -/
theorem finiteDerivationMeasure_eq_toMeasure (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V) :
    G.finiteDerivationMeasure Q hQ R =
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [finiteDerivationMeasure_apply, PMF.toMeasure_apply _ hs]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply]
  rfl

/-- The derivation law of the law of the finite derivations is the measure on the finite derivations
of `Q`, over its total mass. Here `Q` is a proper law and the root finishes with positive
probability. -/
theorem toMeasure_finishingLaw (hQ : G.IsProperLaw Q) {R : V} (hR : 0 < G.extinctionVector Q R) :
    (CriticalSize.derivPMFOfConsistent (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ))
      (mass_finishingLaw hQ) R).toMeasure = (ENNReal.ofReal (G.extinctionVector Q R))⁻¹ •
        (G.finiteDerivationMeasure Q hQ R).map Derivation.withStop := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [← finiteDerivationMeasure_eq_toMeasure, finiteDerivationMeasure_apply,
    tsum_ite_finishingLaw hQ hR (· ∈ s), Measure.smul_apply,
    Measure.map_apply Measurable.of_discrete hs, finiteDerivationMeasure_apply, div_eq_mul_inv,
    smul_eq_mul, mul_comm]
  rfl

/-- **A conditional law read on the finite derivations.** At a rule that finishes with positive
probability, let `f'` read the derivations with a stop and `f` the derivations, the same way on the
finite derivations. The law of `f'` given an event `s` under the law of the finite derivations is
the law of `f` given that the derivation finishes and lies in `s`, under `Q`. Here `Q` is a proper
law. -/
theorem map_cond_finishingLaw {α : Type*} [MeasurableSpace α] (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (s : Set (G.withStop.Derivation R))
    {f' : G.withStop.Derivation R → α} {f : G.Derivation R → α}
    (hf : ∀ τ : G.Derivation R, f' τ.withStop = f τ) :
    ((CriticalSize.derivPMFOfConsistent (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ))
      (mass_finishingLaw hQ) R).toMeasure[|s]).map f' =
      ((G.finiteDerivationMeasure Q hQ R)[|Derivation.withStop ⁻¹' s]).map f := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hm : Measurable (Derivation.withStop (G := G) (R := R)) := Measurable.of_discrete
  have hq0 : (ENNReal.ofReal (G.extinctionVector Q R))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hqt : (ENNReal.ofReal (G.extinctionVector Q R))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hR).ne'
  rw [toMeasure_finishingLaw hQ hR, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.smul_apply, Measure.map_apply hm hs, Measure.restrict_smul, Measure.restrict_map hm hs,
    smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqt), mul_right_comm,
    ENNReal.inv_mul_cancel hq0 hqt, one_mul, Measure.map_smul, Measure.map_smul,
    Measure.map_map Measurable.of_discrete hm]
  exact congrArg _ (congrArg (fun g => Measure.map g _) (funext hf))

/-! ### The offspring system and its critical classes -/

/-- **The offspring system of the law of the finite derivations**, a system on the rules of the
skeleton: every derivation of it finishes. Here `Q` is a proper law. -/
noncomputable abbrev finishingSystem (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    MonotonePolySystem V :=
  G.withStop.offspringSystem (G.finishingLaw Q) (isProperLaw_finishingLaw hQ).1

/-- **The mean matrix of the law of the finite derivations** is that of the rows conditioned on
finishing. -/
theorem meanMatrix_finishingLaw (Q : G.ProdFun) :
    G.withStop.meanMatrix (G.finishingLaw Q) = G.meanMatrix (G.extinctionDualRows Q) := by
  ext R S
  rw [meanMatrix_apply, meanMatrix_apply]
  refine (Fintype.sum_option (α := G.Production R) _).trans ?_
  simp [finishingLaw]

/-- **The conditioned system of a law is the offspring system of the law of its finite
derivations**, read on the pairs over the one residue modulo `1`. Here `Q` is a proper law. -/
theorem evalReal_conditionedSystem (hQ : G.IsProperLaw Q) (y : V × ZMod 1 → ℝ) (R : V)
    (j : ZMod 1) :
    (G.conditionedSystem Q hQ).evalReal y (R, j) =
      (G.finishingSystem Q hQ).evalReal (fun S => y (S, 0)) R := by
  classical
  refine (sum_coeff_conditionedSystem hQ R j (fun k => ∏ x, y x ^ (G.conditionedSystem Q
      hQ).exponent (R, j) k x) 1
    (fun p => ∏ S, y (S, 0) ^ G.mult R p S) ?_ fun b => ?_).trans ?_
  · exact Finset.prod_eq_one fun x _ => pow_zero _
  · refine ((Equiv.prodUnique V (ZMod 1)).symm.prod_comp _).symm.trans (Finset.prod_congr rfl fun S
      _ => ?_)
    exact congrArg _ (exponent_conditionedSystem hQ R j b S 0)
  · refine Eq.trans ?_ (Fintype.sum_option (α := G.Production R) _).symm
    change _ = (if G.extinctionVector Q R = 0 then 1 else 0) * ∏ S, y (S, 0) ^ 0 +
      ∑ p : G.Production R, G.extinctionDualRows Q R p * ∏ S, y (S, 0) ^ G.mult R p S
    split_ifs with hR
    · simp [hR]
    · rw [zero_mul, zero_add]

/-- The mean matrix of the conditioned system is that of the rows conditioned on finishing, read on
the pairs over the one residue modulo `1`. Here `Q` is a proper law. -/
theorem meanMatrix_conditionedSystem (hQ : G.IsProperLaw Q) : (G.conditionedSystem Q hQ).meanMatrix
    =
    (G.meanMatrix (G.extinctionDualRows Q)).submatrix Prod.fst Prod.fst := by
  ext ⟨R, j⟩ ⟨S, i⟩
  rcases (extinctionVector_nonneg_of_isProperLaw hQ R).eq_or_lt with hR | hR
  · rw [meanMatrix_conditionedSystem_eq_zero hQ hR.symm, Matrix.submatrix_apply, meanMatrix_apply]
    simp [← hR]
  · exact meanMatrix_conditionedSystem_eq hQ hR S j i

/-- The mean matrix of the rows conditioned on finishing is nonnegative. Here `Q` is a proper law.
-/
theorem meanMatrix_extinctionDualRows_nonneg (hQ : G.IsProperLaw Q) (R S : V) :
    0 ≤ G.meanMatrix (G.extinctionDualRows Q) R S := by
  rw [← meanMatrix_finishingLaw]
  exact (G.finishingSystem Q hQ).meanMatrix_nonneg R S

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

/-- **The critical classes given finishing** are the critical classes of `M_Q` whose rules finish
with probability one. Here `Q` is a proper law. -/
theorem isCriticalClass_extinctionDualRows_iff (hQ : G.IsProperLaw Q) {C : Set V} :
    IsCriticalClass (G.meanMatrix (G.extinctionDualRows Q)) C ↔ G.IsFinishingCriticalClass Q C := by
  rw [← isCriticalClass_conditionedSystem_iff hQ, meanMatrix_conditionedSystem hQ,
    isCriticalClass_submatrix_fst_iff]

/-- **The critical height given finishing** is the greatest height of a critical class whose rules
finish with probability one and through which a derivation of positive probability passes. Here `Q`
is a proper law. -/
theorem ruleHeight_extinctionDualRows (hQ : G.IsProperLaw Q) (R : V) :
    ruleHeight (G.meanMatrix (G.extinctionDualRows Q)) R = G.criticalHeight Q R := by
  rw [← ruleHeight_conditionedSystem hQ R 0, meanMatrix_conditionedSystem hQ,
    ruleHeight_submatrix_fst]

/-- The height of a critical class whose rules finish with probability one is the same given
finishing. Here `Q` is a proper law. -/
theorem classHeight_extinctionDualRows (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) :
    classHeight (G.meanMatrix (G.extinctionDualRows Q)) C = classHeight (G.meanMatrix Q) C := by
  rw [← classHeight_conditionedSystem hQ hC, meanMatrix_conditionedSystem hQ,
    classHeight_submatrix_fst]

/-- A critical class whose rules finish with probability one lies below, or holds, a rule given
finishing exactly when a derivation of positive probability from the rule passes through it. Here
`Q` is a proper law. -/
theorem reachesClass_extinctionDualRows_iff (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) (R : V) :
    ReachesClass (G.meanMatrix (G.extinctionDualRows Q)) R C ↔ (G.sizesThrough Q R C).Nonempty := by
  rw [← reachesClass_conditionedSystem_iff hQ hC R 0, meanMatrix_conditionedSystem hQ]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨(c, 0), hc, reachable_submatrix_fst_iff.2 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c.1, hc, reachable_submatrix_fst_iff.1 h⟩

omit [DecidableEq V] in
/-- At a rule that finishes with probability one the row of the mean matrix is unchanged by
conditioning on finishing. Here `Q` is a proper law. -/
theorem meanMatrix_extinctionDualRows_of_eq_one (hQ : G.IsProperLaw Q) {R : V}
    (hR : G.extinctionVector Q R = 1) (S : V) :
    G.meanMatrix (G.extinctionDualRows Q) R S = G.meanMatrix Q R S := by
  rw [meanMatrix_apply, meanMatrix_apply]
  exact Finset.sum_congr rfl fun p _ => by
    rw [extinctionDualRows_eq_of_extinctionVector_eq_one hQ hR]

end

end PricedGrammars.Skeleton
