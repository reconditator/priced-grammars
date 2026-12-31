/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeightOnDerivations
public import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemSizeLaw
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# Critical heights, size periods and size constants of a proper law

Let `Q` be a proper law on a finite skeleton, `M_Q` its mean matrix and `q_R` the probability that a
derivation from the rule `R` finishes. A critical class of `M_Q` finishes surely when `q = 1` on it.
The critical height of a rule is the greatest height of such a class that a derivation of positive
probability from the rule passes through, `0` if there is none; at a residue `j` modulo `D` the same
is taken over the derivations of size `≡ j (mod D)`. This module defines these heights, the common
multiples of the size periods and the size constants `c_R` of a rule and `c_{R,j}` of a rule at a
residue. It proves that they are the heights, size periods and size constants of the conditioned
system of `Q`, the law conditioned on finishing written as a polynomial system.

## Main definitions

* `PricedGrammars.Skeleton.sizesThrough` — the sizes of the derivations of positive probability from
  `R` with a node in a set of rules.
* `PricedGrammars.Skeleton.criticalHeight`, `PricedGrammars.Skeleton.criticalHeightAt` — the
  critical height of a rule, and at a residue.
* `PricedGrammars.Skeleton.IsSizePeriodMultiple` — a common multiple of the size periods of the
  critical classes that finish surely.
* `PricedGrammars.Skeleton.finishingCriticalClassesOnPath` — the critical classes that finish surely
  met by a downward path.
* `PricedGrammars.Skeleton.sizeConstant`, `PricedGrammars.Skeleton.residueSizeConstant` — `c_R` and
  `c_{R,j}`.

## Main results

All at a proper law `Q`.

* `PricedGrammars.Skeleton.criticalHeight_le_iff`,
  `PricedGrammars.Skeleton.criticalHeightAt_le_iff` — a critical height is at most `k` exactly when
  every critical class that finishes surely and that the derivations pass through has height at most
  `k`.
* `PricedGrammars.Skeleton.criticalHeight_eq_sup` — the critical height of a rule is the greatest of
  its critical heights at the residues modulo any `D ≥ 1`.
* `PricedGrammars.Skeleton.criticalHeight_of_mem_isFinishingCriticalClass` — a rule of a critical
  class that finishes surely has the height of the class.
* `PricedGrammars.Skeleton.exists_residues_of_isFinishingCriticalClass` — the residues of the sizes
  modulo the size period of a critical class that finishes surely, at its rules and at the rules it
  reaches, with their congruence at every production of positive probability.
* `PricedGrammars.Skeleton.dvd_sizePeriod_sizeSupport_iff_exists_residues` — a finite test for the
  size period of a rule that finishes with probability one.
* `PricedGrammars.Skeleton.classHeight_conditionedSystem`,
  `PricedGrammars.Skeleton.criticalHeightAt_conditionedSystem`,
  `PricedGrammars.Skeleton.ruleHeight_conditionedSystem`,
  `PricedGrammars.Skeleton.isSizePeriodMultiple_conditionedSystem_iff` — the heights and the size
  periods are those of the conditioned system.
* `PricedGrammars.Skeleton.isSizeConstant_iff_of_forall_extinctionVector_eq_one` — where every rule
  finishes with probability one the recursion of the size constant on `M_Q`, at any family of Perron
  pairs of the critical classes, has exactly one solution, `c`.
* `PricedGrammars.Skeleton.exists_isSizeConstant_conditionedSystem`,
  `PricedGrammars.Skeleton.isSizeConstant_conditionedSystem_iff` — at any proper law the recursion
  on the conditioned system has exactly one solution, `c`, and it is positive.
* `PricedGrammars.Skeleton.residueSizeConstant_eq_of_isSizeConstant` — `c_{R,j}` from any solution
  of the recursion on the residue copy of the conditioned system.

## Modeling decisions

* The height of a critical class `C` is `classHeight (G.meanMatrix Q) C`, over descending chains of
  critical classes of `M_Q`: a critical class reached by one that finishes surely finishes surely
  (`PricedGrammars.Skeleton.IsFinishingCriticalClass.of_classAbove`).
* `criticalHeight` is not `ruleHeight (G.meanMatrix Q)`: a rule may reach a critical class of `M_Q`
  that does not finish surely.
* The size period of a critical class that finishes surely is `sizePeriod (G.sizeSupport Q R)` of
  any of its rules.
* `IsSizePeriodMultiple` holds at `D = 0`, which every number divides; `D ≥ 1` is asked separately
  where it is needed.
* The size constants are read on the conditioned system. At a rule that never finishes it has the
  one size `1`, and there `sizeConstant` is that of a rule of height zero; the size law multiplies
  it by `q_R = 0`.
* `Matrix.amplified (G.meanMatrix Q) C` is `C` with the rules it reaches along `M_Q`. The residues
  of `exists_residues_of_isFinishingCriticalClass` are one natural number at every rule, read modulo
  the size period; they are constrained on this set only.
* A vector on the pairs of the conditioned system is written as a vector on the rules,
  `fun x => c x.1`: there is one pair above each rule.

## Scope

* No asymptotic statement is made here.

## Tags

critical class, critical height, size period, size constant, derivation, finishing probability
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail PricedGrammars.DerivationNodes

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V]

/-! ### Heights and size periods on derivations -/

/-- The **sizes through `C`**: the sizes of the derivations of positive probability from `R` that
have a node whose rule is in `C`. -/
def sizesThrough (G : Skeleton V) (Q : G.ProdFun) (R : V) (C : Set V) : Set ℕ :=
  {n | ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q ∧
    ∃ ν : Node τ, ν.rule ∈ C}

variable [DecidableEq V]

open scoped Classical in
/-- The **critical height of a rule at a residue** `j` modulo `D`: the greatest height of a critical
class that finishes surely and that a derivation of positive probability from `R` of size
`≡ j (mod D)` passes through, `0` if there is none. -/
def criticalHeightAt (G : Skeleton V) (Q : G.ProdFun) (D : ℕ) (R : V) (j : ZMod D) : ℕ :=
  (Finset.univ.filter fun C => G.IsFinishingCriticalClass Q C ∧
    ∃ n : ℕ, (n : ZMod D) = j ∧ n ∈ G.sizesThrough Q R C).sup (classHeight (G.meanMatrix Q))

open scoped Classical in
/-- The **critical height of a rule**: the greatest height of a critical class that finishes surely
and that a derivation of positive probability from `R` passes through, `0` if there is none. -/
def criticalHeight (G : Skeleton V) (Q : G.ProdFun) (R : V) : ℕ :=
  (Finset.univ.filter fun C => G.IsFinishingCriticalClass Q C ∧ (G.sizesThrough Q R C).Nonempty).sup
    (classHeight (G.meanMatrix Q))

/-- `D` is a **common multiple of the size periods**: the size period of every rule of every
critical class that finishes surely divides `D`. -/
def IsSizePeriodMultiple (G : Skeleton V) (Q : G.ProdFun) (D : ℕ) : Prop :=
  ∀ C, G.IsFinishingCriticalClass Q C → ∀ R ∈ C, sizePeriod (G.sizeSupport Q R) ∣ D

/-- The **critical classes that finish surely met by the path** from the root to a node. -/
def finishingCriticalClassesOnPath {G : Skeleton V} (Q : G.ProdFun) {R : V} {τ : G.Derivation R}
    (ν : Node τ) : Set (Set V) :=
  {C | G.IsFinishingCriticalClass Q C ∧ ∃ S ∈ C, S ∈ ν.rulesOnPath}

/-! ### The constants -/

/-- The **size constant** `c_R` of a rule under a proper law: that of its conditioned system. -/
def sizeConstant (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (R : V) : ℝ :=
  (G.conditionedSystem Q hQ).sizeConstant (R, 0)

/-- The **size constant of a rule at a residue** `c_{R,j}` under a proper law: that of its
conditioned system. It is `0` where no derivation of positive probability has a size `≡ j (mod D)`,
except at a rule that never finishes, where it is that of the one size `1`. -/
def residueSizeConstant (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (D : ℕ) [NeZero D]
    (R : V) (j : ZMod D) : ℝ :=
  (G.conditionedSystem Q hQ).residueSizeConstant D (R, 0) j

variable {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)

omit [DecidableEq V] in
/-- A size through a set of rules is the size of a derivation of positive probability. -/
theorem mem_sizeSupport_of_mem_sizesThrough {R : V} {C : Set V} {n : ℕ}
    (h : n ∈ G.sizesThrough Q R C) : n ∈ G.sizeSupport Q R := by
  obtain ⟨τ, hn, hp, -⟩ := h
  exact mem_sizeSupport_iff.2 ⟨τ, hn, hp⟩

/-- The critical height of a rule is the greatest of its critical heights at the residues modulo any
`D ≥ 1`. -/
theorem criticalHeight_eq_sup (Q : G.ProdFun) (D : ℕ) [NeZero D] (R : V) :
    G.criticalHeight Q R = Finset.univ.sup (G.criticalHeightAt Q D R) := by
  classical
  refine le_antisymm (Finset.sup_le fun C hC => ?_) (Finset.sup_le fun j _ =>
    Finset.sup_mono fun C hC => ?_)
  · obtain ⟨-, hC, n, hn⟩ := Finset.mem_filter.1 hC
    refine le_trans ?_
      (Finset.le_sup (f := G.criticalHeightAt Q D R) (Finset.mem_univ (n : ZMod D)))
    exact Finset.le_sup (f := classHeight (G.meanMatrix Q))
      (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC, n, rfl, hn⟩)
  · obtain ⟨-, hC, n, -, hn⟩ := Finset.mem_filter.1 hC
    exact Finset.mem_filter.2 ⟨Finset.mem_univ C, hC, n, hn⟩

/-- The critical height at `j` is `0` where no derivation of positive probability from `R` has a
size `≡ j (mod D)`. -/
theorem criticalHeightAt_eq_zero_of_forall_notMem {D : ℕ} {R : V} {j : ZMod D}
    (h : ∀ n ∈ G.sizeSupport Q R, (n : ZMod D) ≠ j) : G.criticalHeightAt Q D R j = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
  obtain ⟨-, -, n, hn, hp⟩ := Finset.mem_filter.1 hC
  exact absurd hn (h n (mem_sizeSupport_of_mem_sizesThrough hp))

/-- The critical height of a rule is at most `k` exactly when every critical class that finishes
surely and that a derivation of positive probability from the rule passes through has height at most
`k`. -/
theorem criticalHeight_le_iff {R : V} {k : ℕ} : G.criticalHeight Q R ≤ k ↔
    ∀ C, G.IsFinishingCriticalClass Q C → (G.sizesThrough Q R C).Nonempty →
      classHeight (G.meanMatrix Q) C ≤ k := by
  classical
  simp only [criticalHeight, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    and_imp]

/-- The critical height of a rule at a residue `j` modulo `D` is at most `k` exactly when every
critical class that finishes surely and that a derivation of positive probability and of size
`≡ j (mod D)` from the rule passes through has height at most `k`. -/
theorem criticalHeightAt_le_iff {D : ℕ} {R : V} {j : ZMod D} {k : ℕ} :
    G.criticalHeightAt Q D R j ≤ k ↔ ∀ C, G.IsFinishingCriticalClass Q C →
      (∃ n : ℕ, (n : ZMod D) = j ∧ n ∈ G.sizesThrough Q R C) →
        classHeight (G.meanMatrix Q) C ≤ k := by
  classical
  simp only [criticalHeightAt, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    and_imp]

include hQ

/-- A critical class of `M_Q` reached by a critical class that finishes surely finishes surely. Here
`Q` is a proper law and `M_Q` its mean matrix. -/
theorem IsFinishingCriticalClass.of_classAbove {C C' : Set V} (hC : G.IsFinishingCriticalClass Q C)
    (hC' : IsCriticalClass (G.meanMatrix Q) C') (h : ClassAbove (G.meanMatrix Q) C C') :
    G.IsFinishingCriticalClass Q C' := by
  obtain ⟨c, hc⟩ := hC.1.1.nonempty
  exact ⟨hC', fun R hR => extinctionVector_eq_one_of_reachable hQ (hC.2 c hc)
    (h.reachable (meanMatrix_nonneg_of_isProperLaw hQ) hC.1.1 hC'.1 hc hR)⟩

/-! ### The heights and the size periods are those of the conditioned system -/

/-- For critical classes that finish surely, "above" along `M_Q` is "above" along the conditioned
system. Here `Q` is a proper law and `M_Q` its mean matrix. -/
theorem classAbove_conditionedSystem_iff {C C' : Set V} (hC : G.IsFinishingCriticalClass Q C) :
    ClassAbove (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C) (Prod.fst ⁻¹' C') ↔
      ClassAbove (G.meanMatrix Q) C C' := by
  refine and_congr (not_congr (Prod.fst_surjective.preimage_injective.eq_iff)) ⟨?_, ?_⟩
  · rintro ⟨⟨c, i⟩, hc, ⟨c', i'⟩, hc', h⟩
    exact ⟨c, hc, c', hc', (reachable_conditionedSystem_iff hQ (hC.2 c hc) i i').1 h⟩
  · rintro ⟨c, hc, c', hc', h⟩
    exact ⟨(c, 0), hc, (c', 0), hc', (reachable_conditionedSystem_iff hQ (hC.2 c hc) 0 0).2 h⟩

/-- Every class of a descending chain of critical classes of `M_Q` that starts with one that
finishes surely finishes surely. Here `Q` is a proper law and `M_Q` its mean matrix. -/
theorem IsFinishingCriticalClass.of_isClassChain {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    {ℓ : ℕ}
    {c : ℕ → Set V} (hc : IsClassChain (G.meanMatrix Q) C ℓ c) :
    ∀ i < ℓ, G.IsFinishingCriticalClass Q (c i) := by
  intro i
  induction i with
  | zero => exact fun _ => hc.1.symm ▸ hC
  | succ i ih => exact fun hi =>
      (ih (by omega)).of_classAbove hQ (hc.2.1 (i + 1) hi) (hc.2.2 i hi)

/-- The height of a critical class that finishes surely is its height in the conditioned system.
Here `Q` is a proper law. -/
theorem classHeight_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C) :
    classHeight (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C) =
      classHeight (G.meanMatrix Q) C := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, h0, hc, hab⟩ :=
      exists_isClassChain (G.conditionedSystem Q hQ).meanMatrix_nonneg (Prod.fst ⁻¹' C)
    choose c' hc' using fun i => Set.exists_eq_preimage_fst_zmod_one (c i)
    have hfin : ∀ i < classHeight (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C),
        G.IsFinishingCriticalClass Q (c' i) := fun i hi =>
      (isCriticalClass_conditionedSystem_iff hQ).1 (hc' i ▸ hc i hi)
    refine IsClassChain.le_classHeight (meanMatrix_nonneg_of_isProperLaw hQ) (c := c')
      ⟨Prod.fst_surjective.preimage_injective ((hc' 0).symm.trans h0),
        fun i hi => (hfin i hi).1, fun i hi => ?_⟩
    refine (classAbove_conditionedSystem_iff hQ (hfin i (by omega))).1 ?_
    rw [← hc' i, ← hc' (i + 1)]
    exact hab i hi
  · obtain ⟨c, hc⟩ := exists_isClassChain (meanMatrix_nonneg_of_isProperLaw hQ) C
    have hfin := hC.of_isClassChain hQ hc
    exact IsClassChain.le_classHeight (G.conditionedSystem Q hQ).meanMatrix_nonneg
      (c := fun i => Prod.fst ⁻¹' c i) ⟨congrArg _ hc.1,
        fun i hi => (isCriticalClass_conditionedSystem_iff hQ).2 (hfin i hi),
        fun i hi => (classAbove_conditionedSystem_iff hQ (hfin i (by omega))).2 (hc.2.2 i hi)⟩

omit [DecidableEq V] in
/-- The sizes of the conditioned system at a rule `R` whose probability `q_R` of finishing is
positive are the sizes of the derivations of positive probability. Here `Q` is a proper law. -/
theorem sizes_conditionedSystem {R : V} (hR : 0 < G.extinctionVector Q R) (i : ZMod 1) :
    (G.conditionedSystem Q hQ).sizes (R, i) = G.sizeSupport Q R :=
  Set.ext fun _ => (mem_sizes_conditionedSystem_iff hQ hR i).trans mem_sizeSupport_iff.symm

omit [DecidableEq V] in
/-- At a rule `R` whose probability `q_R` of finishing is positive the residue `j` occurs at `R` in
the conditioned system exactly when a derivation of positive probability from `R` has a size
`≡ j (mod D)`. Here `Q` is a proper law. -/
theorem residueMass_conditionedSystem_pos_iff {R : V} (hR : 0 < G.extinctionVector Q R) (i : ZMod 1)
    {D : ℕ}
    {j : ZMod D} : 0 < (G.conditionedSystem Q hQ).residueMass D (R, i) j ↔
      ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j := by
  rw [MonotonePolySystem.residueMass_pos_iff
    (MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one _
      (leastSolution_conditionedSystem hQ)),
    sizes_conditionedSystem hQ hR]

/-- Let `C` be a critical class of `M_Q` that finishes surely. A size of the conditioned system at
`(R, i)` passes through the pairs above `C` exactly when it is a size through `C`. At a rule that
never finishes both sides fail. Here `Q` is a proper law and `M_Q` its mean matrix. -/
theorem passesThrough_conditionedSystem_iff_mem_sizesThrough {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) (R : V)
    (i : ZMod 1) {n : ℕ} : (G.conditionedSystem Q hQ).PassesThrough (Prod.fst ⁻¹' C) (R, i) n ↔
      n ∈ G.sizesThrough Q R C := by
  refine ⟨fun h => (passesThrough_conditionedSystem_iff hQ ?_ i C).1 h, fun h => ?_⟩
  · have hq : G.extinctionVector Q R =
        (G.offspringSystem Q hQ.1).residueMass 1 R i := by
      rw [MonotonePolySystem.residueMass_one (isProbabilistic_offspringSystem hQ),
        extinctionProb_offspringSystem hQ]
    rcases h.reachesClass with h | ⟨c, -, h⟩
    · rw [hC.2 R h]
      exact one_pos
    · rw [hq]
      exact (MonotonePolySystem.residueMass_pos_of_reachable 1 h).1
  · obtain ⟨τ, -, hτ, -⟩ := id h
    have hR := extinctionVector_pos_of_prob_pos hQ τ hτ
    exact (passesThrough_conditionedSystem_iff hQ hR i C).2 h

/-- A rule lies in or reaches, along the conditioned system, a critical class that finishes surely
exactly when a derivation of positive probability from it passes through the class. Here `Q` is a
proper law. -/
theorem reachesClass_conditionedSystem_iff {C : Set V} (hC : G.IsFinishingCriticalClass Q C) (R : V)
    (i : ZMod 1) :
    ReachesClass (G.conditionedSystem Q hQ).meanMatrix (R, i) (Prod.fst ⁻¹' C) ↔
      (G.sizesThrough Q R C).Nonempty :=
  (MonotonePolySystem.reachesClass_iff_exists_passesThrough
    (leastSolution_conditionedSystem hQ)).trans
    (exists_congr fun _ => passesThrough_conditionedSystem_iff_mem_sizesThrough hQ hC R i)

omit hQ in
/-- Two greatest heights over sets of classes agree when the classes correspond and have the same
heights. -/
theorem _root_.PricedGrammars.DepthTail.sup_classHeight_preimage_fst {M : Matrix V V ℝ}
    {N : Matrix (V × ZMod 1) (V × ZMod 1) ℝ} {s : Finset (Set (V × ZMod 1))} {t : Finset (Set V)}
    (hst : ∀ C, Prod.fst ⁻¹' C ∈ s ↔ C ∈ t)
    (h : ∀ C ∈ t, classHeight N (Prod.fst ⁻¹' C) = classHeight M C) :
    s.sup (classHeight N) = t.sup (classHeight M) := by
  refine le_antisymm (Finset.sup_le fun E hE => ?_) (Finset.sup_le fun C hC => ?_)
  · obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
    rw [h C ((hst C).1 hE)]
    exact Finset.le_sup (f := classHeight M) ((hst C).1 hE)
  · rw [← h C hC]
    exact Finset.le_sup (f := classHeight N) ((hst C).2 hC)

/-- **The critical height at a residue is that of the conditioned system.** Here `Q` is a proper
law. -/
theorem criticalHeightAt_conditionedSystem (R : V) (i : ZMod 1) (D : ℕ) (j : ZMod D) :
    (G.conditionedSystem Q hQ).criticalHeightAt D (R, i) j = G.criticalHeightAt Q D R j := by
  classical
  refine sup_classHeight_preimage_fst (fun C => ?_) fun C hC =>
    classHeight_conditionedSystem hQ (Finset.mem_filter.1 hC).2.1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCriticalClass_conditionedSystem_iff hQ]
  exact and_congr_right fun hC => exists_congr fun n =>
    and_congr_right fun _ => passesThrough_conditionedSystem_iff_mem_sizesThrough hQ hC R i

/-- **The critical height of a rule is its height in the conditioned system.** Here `Q` is a proper
law. -/
theorem ruleHeight_conditionedSystem (R : V) (i : ZMod 1) :
    ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, i) = G.criticalHeight Q R := by
  classical
  refine sup_classHeight_preimage_fst (fun C => ?_) fun C hC =>
    classHeight_conditionedSystem hQ (Finset.mem_filter.1 hC).2.1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCriticalClass_conditionedSystem_iff hQ]
  exact and_congr_right fun hC => reachesClass_conditionedSystem_iff hQ hC R i

/-- The critical height of a rule of a critical class that finishes surely is the height of the
class. Here `Q` is a proper law. -/
theorem criticalHeight_of_mem_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {R : V} (hR : R ∈ C) :
    G.criticalHeight Q R = classHeight (G.meanMatrix Q) C := by
  rw [← ruleHeight_conditionedSystem hQ R 0,
    ruleHeight_eq_classHeight (G.conditionedSystem Q hQ).meanMatrix_nonneg
      ((isCriticalClass_conditionedSystem_iff hQ).2 hC) (show (R, 0) ∈ Prod.fst ⁻¹' C from hR),
    classHeight_conditionedSystem hQ hC]

/-- A rule that never finishes has critical height zero. Here `Q` is a proper law. -/
theorem criticalHeight_eq_zero_of_extinctionVector_eq_zero {R : V}
    (hR : G.extinctionVector Q R = 0) :
    G.criticalHeight Q R = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
  obtain ⟨-, -, n, τ, -, hτ, -⟩ := Finset.mem_filter.1 hC
  exact absurd hR (extinctionVector_pos_of_prob_pos hQ τ hτ).ne'

/-- The size period of a critical class that finishes surely, in the conditioned system, is the size
period of the sizes of any of its rules. Here `Q` is a proper law. -/
theorem classSizePeriod_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C) {R : V}
    (hR : R ∈ C) :
    (G.conditionedSystem Q hQ).classSizePeriod (Prod.fst ⁻¹' C) =
      sizePeriod (G.sizeSupport Q R) := by
  rw [MonotonePolySystem.classSizePeriod_eq_sizePeriod (leastSolution_conditionedSystem hQ)
    ((isCriticalClass_conditionedSystem_iff hQ).2 hC).1 (R := (R, 0)) hR,
    sizes_conditionedSystem hQ (by rw [hC.2 R hR]; exact one_pos)]

/-- **The common multiples of the size periods are those of the conditioned system.** Here `Q` is a
proper law. -/
theorem isSizePeriodMultiple_conditionedSystem_iff {D : ℕ} :
    (G.conditionedSystem Q hQ).IsSizePeriodMultiple D ↔ G.IsSizePeriodMultiple Q D := by
  refine ⟨fun h C hC R hR => ?_, fun h E hE => ?_⟩
  · rw [← classSizePeriod_conditionedSystem hQ hC hR]
    exact h _ ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
  · obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
    have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
    obtain ⟨R, hR⟩ := hC.1.1.nonempty
    rw [classSizePeriod_conditionedSystem hQ hC hR]
    exact h C hC R hR

/-- The critical classes that finish surely met by a path are the critical classes of the
conditioned system that it meets. Here `Q` is a proper law. -/
theorem conditionedCriticalClassesOnPath_eq {R : V} {τ : G.Derivation R} (ν : Node τ) :
    conditionedCriticalClassesOnPath hQ ν = finishingCriticalClassesOnPath Q ν :=
  Set.ext fun _ => and_congr_left' (isCriticalClass_conditionedSystem_iff hQ)

/-- A common multiple `D ≥ 1` of the size periods of the critical classes that finish surely exists.
Here `Q` is a proper law.
-/
theorem exists_isSizePeriodMultiple : ∃ D, 0 < D ∧ G.IsSizePeriodMultiple Q D := by
  obtain ⟨D, hD0, hD⟩ :=
    MonotonePolySystem.exists_isSizePeriodMultiple (leastSolution_conditionedSystem hQ)
  exact ⟨D, hD0, (isSizePeriodMultiple_conditionedSystem_iff hQ).1 hD⟩

/-! ### The constants where every rule finishes with probability one -/

omit hQ in
/-- The size constant of a proper law is positive at every rule. -/
theorem sizeConstant_pos (hQ : G.IsProperLaw Q) (R : V) : 0 < G.sizeConstant Q hQ R :=
  MonotonePolySystem.sizeConstant_pos (leastSolution_conditionedSystem hQ) _

/-- Where every rule finishes with probability one, the critical height of a rule is the greatest
height of a critical class of `M_Q` that the rule lies in or reaches. Here `Q` is a proper law and
`M_Q` its mean matrix. -/
theorem criticalHeight_eq_ruleHeight (hfin : ∀ R, G.extinctionVector Q R = 1) (R : V) :
    G.criticalHeight Q R = ruleHeight (G.meanMatrix Q) R := by
  classical
  rw [← ruleHeight_conditionedSystem hQ R 0]
  refine sup_classHeight_preimage_fst (fun C => ?_) fun C hC =>
    classHeight_conditionedSystem hQ ⟨(Finset.mem_filter.1 hC).2.1, fun S _ => hfin S⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCriticalClass_conditionedSystem_iff hQ]
  refine and_congr ⟨fun h => h.1, fun h => ⟨h, fun S _ => hfin S⟩⟩ (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨⟨c, i⟩, hc, h⟩
    exact ⟨c, hc, (reachable_conditionedSystem_iff hQ (hfin R) 0 i).1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨(c, 0), hc, (reachable_conditionedSystem_iff hQ (hfin R) 0 0).2 h⟩

omit [DecidableEq V] hQ in
/-- Where every rule finishes with probability one the least solution of the offspring system is
`1`. Here `Q` is a proper law. -/
theorem leastSolution_offspringSystem_eq_one (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, G.extinctionVector Q R = 1) : (G.offspringSystem Q hQ.1).leastSolution = 1 :=
  funext fun R => (ENNReal.toReal_eq_one_iff _).1
    ((congrFun (extinctionProb_offspringSystem hQ) R).trans (hfin R))

omit hQ in
/-- **Where every rule finishes with probability one**, the size constant of the law is the one of
its offspring system (`PricedGrammars.DepthTail.IsSizeConstant.eq_sizeConstant`), so it solves the
recursion of the size constant on `M_Q`, at every family of Perron pairs. Here `Q` is a proper law
and `M_Q` its mean matrix.
-/
theorem isSizeConstant_sizeConstant (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, G.extinctionVector Q R = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily (G.meanMatrix Q) u v) :
    IsSizeConstant (G.offspringSystem Q hQ.1) u v (G.sizeConstant Q hQ) := by
  have h1 := leastSolution_offspringSystem_eq_one hQ hfin
  have h : G.sizeConstant Q hQ = (G.offspringSystem Q hQ.1).sizeConstant := funext fun R =>
    MonotonePolySystem.sizeConstant_eq_of_treeCoeff_eq (leastSolution_conditionedSystem hQ) h1
      (fun n => by
        have h2 := toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R 0 n
        rw [hfin R, one_mul] at h2
        rw [← h2, toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1])
      ((ruleHeight_conditionedSystem hQ R 0).trans (criticalHeight_eq_ruleHeight hQ hfin R))
  rw [h]
  exact MonotonePolySystem.isSizeConstant_sizeConstant h1 huv

/-! ### The size constant is the one solution of its recursion -/

/-- **The recursion of the size constant on the conditioned system has one solution**, the size
constant of the law, at every family of Perron pairs of that system. The system has one pair above
each rule, so a vector on its pairs is a vector `c` on the rules. Here `Q` is a proper law. -/
theorem isSizeConstant_conditionedSystem_iff {u v : Set (V × ZMod 1) → V × ZMod 1 → ℝ}
    (huv : IsPerronFamily (G.conditionedSystem Q hQ).meanMatrix u v) {c : V → ℝ} :
    IsSizeConstant (G.conditionedSystem Q hQ) u v (fun x => c x.1) ↔ c = G.sizeConstant Q hQ := by
  have h0 : (fun x : V × ZMod 1 => G.sizeConstant Q hQ x.1) =
    (G.conditionedSystem Q hQ).sizeConstant :=
    funext fun x => congrArg (G.conditionedSystem Q hQ).sizeConstant
      (Prod.ext rfl (Subsingleton.elim _ _) : (x.1, (0 : ZMod 1)) = x)
  refine ⟨fun h => funext fun R => ?_, fun h => ?_⟩
  · exact congrFun (h.eq_sizeConstant (leastSolution_conditionedSystem hQ) huv) (R, 0)
  · rw [h, h0]
    exact MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ) huv

/-- **The size constant of a proper law exists, is unique and is positive.** At every family of
Perron pairs of the conditioned system the recursion of the size constant has exactly one solution
on the rules, and it is positive at every rule. -/
theorem exists_isSizeConstant_conditionedSystem {u v : Set (V × ZMod 1) → V × ZMod 1 → ℝ}
    (huv : IsPerronFamily (G.conditionedSystem Q hQ).meanMatrix u v) :
    ∃ c : V → ℝ, IsSizeConstant (G.conditionedSystem Q hQ) u v (fun x => c x.1) ∧ (∀ R, 0 < c R) ∧
      ∀ c' : V → ℝ, IsSizeConstant (G.conditionedSystem Q hQ) u v (fun x => c' x.1) → c' = c :=
  ⟨G.sizeConstant Q hQ, (isSizeConstant_conditionedSystem_iff hQ huv).2 rfl, sizeConstant_pos hQ,
    fun _ h => (isSizeConstant_conditionedSystem_iff hQ huv).1 h⟩

/-- **Where every rule finishes with probability one the recursion of the size constant on `M_Q` has
one solution**, the size constant of the law, at every family of Perron pairs of the critical
classes. Here `Q` is a proper law and `M_Q` its mean matrix. -/
theorem isSizeConstant_iff_of_forall_extinctionVector_eq_one
    (hfin : ∀ R, G.extinctionVector Q R = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily (G.meanMatrix Q) u v) {c : V → ℝ} :
    IsSizeConstant (G.offspringSystem Q hQ.1) u v c ↔ c = G.sizeConstant Q hQ := by
  have h1 := leastSolution_offspringSystem_eq_one hQ hfin
  have h := isSizeConstant_sizeConstant hQ hfin huv
  refine ⟨fun hc => ?_, fun hc => hc ▸ h⟩
  rw [hc.eq_sizeConstant h1 huv, h.eq_sizeConstant h1 huv]

/-- **The size constant at a residue from any solution of the recursion on the residue copy.** Let
`K` be the residue copy of the conditioned system at the modulus `D ≥ 1` and `c` a solution of the
recursion of the size constant on `K`, at any family of Perron pairs of `K`. Then
`c_{R,j} = m(R, j) c(R, j)`, `m(R, j)` the mass of the sizes of the conditioned system at `R` on the
residue `j`. Here `Q` is a proper law. -/
theorem residueSizeConstant_eq_of_isSizeConstant {D : ℕ} [NeZero D]
    {u v : Set ((V × ZMod 1) × ZMod D) → (V × ZMod 1) × ZMod D → ℝ}
    (huv : IsPerronFamily ((G.conditionedSystem Q hQ).residueCopy D).meanMatrix u v)
    {c : (V × ZMod 1) × ZMod D → ℝ}
    (hc : IsSizeConstant ((G.conditionedSystem Q hQ).residueCopy D) u v c) (R : V) (j : ZMod D) :
    G.residueSizeConstant Q hQ D R j =
      (G.conditionedSystem Q hQ).residueMass D (R, 0) j * c ((R, 0), j) := by
  rw [hc.eq_sizeConstant (MonotonePolySystem.leastSolution_residueCopy D
    (MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one _
      (leastSolution_conditionedSystem hQ))) huv]
  rfl

/-! ### The residues of the sizes -/

/-- From a rule that finishes with probability one, the size period of its sizes divides that of the
sizes of every rule it reaches along `M_Q`. Here `Q` is a proper law and `M_Q` its mean matrix. -/
theorem sizePeriod_sizeSupport_dvd_of_reachable {R T : V} (hR : G.extinctionVector Q R = 1)
    (h : Reachable (G.meanMatrix Q) R T) :
    sizePeriod (G.sizeSupport Q R) ∣ sizePeriod (G.sizeSupport Q T) := by
  have hT := extinctionVector_eq_one_of_reachable hQ hR h
  have h1 := MonotonePolySystem.sizePeriod_sizes_dvd_of_reachable
    (leastSolution_conditionedSystem hQ)
    ((reachable_conditionedSystem_iff hQ hR 0 0).2 h)
  rwa [sizes_conditionedSystem hQ (by rw [hR]; exact one_pos),
    sizes_conditionedSystem hQ (by rw [hT]; exact one_pos)] at h1

/-- **Residues that satisfy the congruences are the residues of the sizes.** Let `C` be a set of
rules and `r` a number at every rule with `r_R ≡ 1 + Σ_S c_p(S) r_S (mod e)` at every production `p`
of positive probability of every rule `R` in `C` or reached from it along `M_Q`. Then every size of
a derivation of positive probability from such a rule `R` is `≡ r_R (mod e)`. Here `Q` is a proper
law, `M_Q` its mean matrix, `e` a natural number and `c_p(S)` the number of references to `S` in the
production `p`. -/
theorem modEq_of_mem_sizeSupport_of_forall_residues {C : Set V} {e : ℕ} {r : V → ℕ}
    (hr : ∀ R ∈ amplified (G.meanMatrix Q) C, ∀ p : G.Production R, 0 < Q R p →
      r R ≡ 1 + ∑ S, G.mult R p S * r S [MOD e]) {R : V}
    (hR : R ∈ amplified (G.meanMatrix Q) C) {n : ℕ} (hn : n ∈ G.sizeSupport Q R) :
    n ≡ r R [MOD e] := by
  refine Int.natCast_modEq_iff.1 (MonotonePolySystem.modEq_of_forall_residues
    (F := G.offspringSystem Q hQ.1) (C := C) (r := fun S => (r S : ℤ)) (fun S hS p hp => ?_) hR
    ((mem_sizeSupport_iff_treeCoeff_pos hQ).1 hn))
  exact_mod_cast Int.natCast_modEq_iff.2 (hr S hS p hp)

/-- **The residues of the sizes, at a rule that finishes with probability one.** Let `R` finish with
probability `q_R = 1` and let `e` divide the size period of `R`. Then `R` and the rules it reaches
along `M_Q` carry numbers `r` such that every size of a derivation of positive probability from such
a rule `S` is `≡ r_S (mod e)` and `r_S ≡ 1 + Σ_T c_p(T) r_T (mod e)` at every production `p` of `S`
of positive probability. Here `Q` is a proper law, `M_Q` its mean matrix and `c_p(T)` the number of
references to `T` in the production `p`. -/
theorem exists_residues_of_dvd_sizePeriod {R : V} (hR : G.extinctionVector Q R = 1) {e : ℕ}
    (he : e ∣ sizePeriod (G.sizeSupport Q R)) :
    ∃ r : V → ℕ, (∀ S ∈ amplified (G.meanMatrix Q) {R}, ∀ n ∈ G.sizeSupport Q S,
        n ≡ r S [MOD e]) ∧
      ∀ S ∈ amplified (G.meanMatrix Q) {R}, ∀ p : G.Production S, 0 < Q S p →
        r S ≡ 1 + ∑ T, G.mult S p T * r T [MOD e] := by
  classical
  have hq : ∀ S ∈ amplified (G.meanMatrix Q) {R}, G.extinctionVector Q S = 1 ∧
      e ∣ sizePeriod (G.sizeSupport Q S) := by
    rintro S (rfl | ⟨_, rfl, h⟩)
    · exact ⟨hR, he⟩
    · exact ⟨extinctionVector_eq_one_of_reachable hQ hR h,
        he.trans (sizePeriod_sizeSupport_dvd_of_reachable hQ hR h)⟩
  have hne : ∀ S, G.extinctionVector Q S = 1 → (G.sizeSupport Q S).Nonempty := fun S hS => by
    rw [← sizes_conditionedSystem hQ (by rw [hS]; exact one_pos) 0]
    exact MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) _
  have hr : ∃ r : V → ℕ, ∀ S, G.extinctionVector Q S = 1 → r S ∈ G.sizeSupport Q S :=
    ⟨fun S => if h : G.extinctionVector Q S = 1 then (hne S h).some else 0, fun S hS => by
      simp only [dif_pos hS]
      exact (hne S hS).some_mem⟩
  obtain ⟨r, hr⟩ := hr
  have hsize : ∀ S ∈ amplified (G.meanMatrix Q) {R}, ∀ n ∈ G.sizeSupport Q S,
      n ≡ r S [MOD e] := fun S hS n hn => ((Nat.modEq_iff_dvd).2
    ((dvd_sizePeriod_iff _ e).1 (Int.natCast_dvd_natCast.2 (hq S hS).2) _
      (hr S (hq S hS).1) n hn))
  refine ⟨r, hsize, fun S hS p hp => ((hsize S hS _ ?_).symm)⟩
  refine (mem_sizeSupport_iff_treeCoeff_pos hQ).2 (MonotonePolySystem.mem_sizes_iff.2
    ⟨p, hp, fun z => r z.1, fun z => ?_, ?_⟩)
  · refine (mem_sizeSupport_iff_treeCoeff_pos hQ).1 (hr z.1 ?_)
    exact extinctionVector_eq_one_of_reachable hQ (hq S hS).1 (reachable_of_apply_pos
      (MonotonePolySystem.meanMatrix_pos_of_slot (F := G.offspringSystem Q hQ.1) hp z))
  · refine congrArg (1 + ·) ?_
    exact_mod_cast (MonotonePolySystem.sum_slot_eq_sum_exponent_mul
      (F := G.offspringSystem Q hQ.1) p fun S => (r S : ℤ)).symm

/-- **A finite test for the size period, on the grammar.** Let `R` finish with probability
`q_R = 1`. A number `e` divides the size period of the sizes of `R` exactly when `R` and the rules
it reaches along `M_Q` carry numbers `r` with `r_S ≡ 1 + Σ_T c_p(T) r_T (mod e)` at every production
`p` of positive probability of such a rule `S`. Here `Q` is a proper law, `M_Q` its mean matrix and
`c_p(T)` the number of references to `T` in the production `p`. -/
theorem dvd_sizePeriod_sizeSupport_iff_exists_residues {R : V} (hR : G.extinctionVector Q R = 1)
    {e : ℕ} : e ∣ sizePeriod (G.sizeSupport Q R) ↔
      ∃ r : V → ℕ, ∀ S ∈ amplified (G.meanMatrix Q) {R}, ∀ p : G.Production S, 0 < Q S p →
        r S ≡ 1 + ∑ T, G.mult S p T * r T [MOD e] := by
  refine ⟨fun h => (exists_residues_of_dvd_sizePeriod hQ hR h).imp fun _ => And.right, ?_⟩
  rintro ⟨r, hr⟩
  have h : ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD e] := fun n hn =>
    modEq_of_mem_sizeSupport_of_forall_residues hQ hr (subset_amplified _ _ rfl) hn
  exact Int.natCast_dvd_natCast.1 ((dvd_sizePeriod_iff _ e).2 fun n hn n' hn' =>
    Nat.modEq_iff_dvd.1 ((h n' hn').trans (h n hn).symm))

/-- **The residues of the sizes, at a critical class that finishes surely.** Let `C` be such a
class. Its rules have one positive size period `d`, and the rules in `C` and reached from it along
`M_Q` carry numbers `r` such that every size of a derivation of positive probability from such a
rule `R` is `≡ r_R (mod d)`, and `r_R ≡ 1 + Σ_S c_p(S) r_S (mod d)` at every production `p` of `R`
of positive probability. So the sizes of each rule in `C` or reached from it along `M_Q` lie in one
residue class modulo `d`. Here `Q` is a proper law, `M_Q` its mean matrix and `c_p(S)` the number of
references to `S` in the production `p`. -/
theorem exists_residues_of_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) :
    ∃ d : ℕ, 0 < d ∧ (∀ R ∈ C, sizePeriod (G.sizeSupport Q R) = d) ∧
      ∃ r : V → ℕ, (∀ R ∈ amplified (G.meanMatrix Q) C, ∀ n ∈ G.sizeSupport Q R,
          n ≡ r R [MOD d]) ∧
        ∀ R ∈ amplified (G.meanMatrix Q) C, ∀ p : G.Production R, 0 < Q R p →
          r R ≡ 1 + ∑ S, G.mult R p S * r S [MOD d] := by
  obtain ⟨R₀, hR₀⟩ := hC.1.1.nonempty
  have hsub : amplified (G.meanMatrix Q) C ⊆ amplified (G.meanMatrix Q) {R₀} := by
    rintro S (hS | ⟨c, hc, h⟩)
    · exact Or.inr ⟨R₀, rfl, hC.1.1.connected R₀ hR₀ S hS⟩
    · exact Or.inr ⟨R₀, rfl, (hC.1.1.connected R₀ hR₀ c hc).trans
        (meanMatrix_nonneg_of_isProperLaw hQ) h⟩
  obtain ⟨r, h1, h2⟩ := exists_residues_of_dvd_sizePeriod hQ (hC.2 R₀ hR₀) dvd_rfl
  refine ⟨_, ?_, fun R hR => ?_, r, fun R hR => h1 R (hsub hR), fun R hR => h2 R (hsub hR)⟩
  · rw [← classSizePeriod_conditionedSystem hQ hC hR₀]
    exact MonotonePolySystem.classSizePeriod_pos (leastSolution_conditionedSystem hQ)
      ((isCriticalClass_conditionedSystem_iff hQ).2 hC).1
  · rw [← classSizePeriod_conditionedSystem hQ hC hR₀, classSizePeriod_conditionedSystem hQ hC hR]

end PricedGrammars.Skeleton
