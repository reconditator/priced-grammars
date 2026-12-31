/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.BasicFeasibleSolution
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.Convex.BasicFeasibleVertex
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.MergeBack
import PricedGrammars.Estimation.RepricedLawCounts

/-!
# A linear objective on the expected uses

At an admissible grammar `G` with start `s`, fix count conditions `(a_i, a_{i,0})_{i < k}` and a
real objective `lin` on the productions. The flows from `s` meeting the conditions — the vectors
`N ≥ 0` on productions conserving flow with root mass `𝟙_s` and with
`Σ_p a_i(p) N(p) ≤ a_{i,0}` — form a polyhedron `𝒩`, and the linear program asks for
`val = sup_{N ∈ 𝒩} Σ_p lin(p) N(p)` in `[−∞, ∞]`. This file relates `val` to the expected uses of
the laws on derivations from `s` and of the share vectors.

## Main results

* `Skeleton.sum_mul_expectedCountsUnder_le_iSup_flow` — at an admissible grammar, the objective
  at the expected uses of a probability law of finite mean size meeting the conditions is at most
  `val`.
* `Skeleton.iSup_flow_le_of_forall_pos` — when some strictly positive flow from `s` meets the
  conditions, `val` is at most any bound on the objective over the strictly positive flows
  meeting them.
* `Skeleton.iSup_expectedCountsUnder_eq_iSup_flow` — at an admissible grammar, when some strictly
  positive flow from `s` meets the conditions, with equality allowed, the supremum of the objective
  over the laws of finite mean size meeting the conditions is `val`, and so is its supremum over the
  share vectors whose expected uses meet them, at every admissible charge, on either arm.
* `Skeleton.conservesFlow_meets_iff_mem_feasibleSet` — on every skeleton, `𝒩` read on the
  coordinates `⟨R, p⟩` is the polyhedron `{x ≥ 0 : A x = 𝟙_s, C x ≤ a_0}` of linear programming,
  with `|V|` equality rows and `k` inequality rows.
* `Skeleton.exists_mem_extremePoints_flow_eq_iSup` — on every skeleton, if `𝒩` is nonempty and
  `val < ⊤`, `val` is attained at an extreme point of `𝒩` with at most `|V| + k` positive entries.
* `Skeleton.exists_law_eq_iSup_flow_iff` — at an admissible grammar, `val` is attained by a law of
  finite mean size meeting the conditions exactly when it is attained at an anchored `N ∈ 𝒩`; every
  anchored `N ∈ 𝒩` is the expected uses of the law at its count-system shares, a gated closed share
  vector of the priced skeleton, at every admissible charge and base share vector, on either arm.

## Modeling decisions

* **Expected uses.** The expected uses of a law `μ` are `Skeleton.expectedCountsUnder μ`, in `ℝ`;
  those of a share vector `m` at a charge on an arm are `Skeleton.drawnUses`. Laws are probability
  measures on `G.Derivation s` with finite mean size (`Skeleton.HasFiniteMeanSize`); since the
  productions are finitely many this is finiteness of every expected use.
* **The value** is written as the `EReal` supremum
  `⨆ N ∈ {N | G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}, Σ lin·N`,
  so it is `⊥` on an empty polyhedron and `⊤` on an unbounded objective.
* **Laws at shares are pricing outputs.** The laws reached are the share law `Skeleton.shareLaw`
  at a share vector, or the law at a gated closed share vector (`Skeleton.repricedMeasure`,
  `Skeleton.cutRepricedMeasure` on the cut arm); the share vectors are the count-system shares
  `Skeleton.countSystemShares` of a flow, with `Skeleton.equalShares` as base shares where a base
  is needed. Nothing is formed but shares and charges.
* **Vertices** are Mathlib's `Set.extremePoints ℝ`, transported through the linear equivalence
  between vectors on productions and functions on `Σ R, G.Production R`; positive entries are
  counted over all productions `⟨R, p⟩`.

## Scope

`sum_mul_expectedCountsUnder_le_iSup_flow`, `iSup_expectedCountsUnder_eq_iSup_flow` and
`exists_law_eq_iSup_flow_iff` need an admissible grammar; the other results hold on every skeleton.
The equality of suprema is proved only where some strictly positive flow from `s` meets the
conditions, and the attainment criterion says nothing about which optimum is anchored; when no
optimum is anchored the value is not attained by laws, and where such a flow exists it is still
approached by them (`LinearObjectiveWitness.optimum_not_law` is such a grammar). The vertex bound
`|V| + k` counts all rows, not the active ones. Unbounded values are covered by the suprema but not
by the vertex result, which needs `val < ⊤`.

## Tags

linear program, expected uses, count conditions, flow polyhedron, vertex,
strictly positive flow, anchored
-/

@[expose] public section

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The value bounds every law.** At an admissible grammar with start `s`, the value of a linear
objective at the expected uses of a probability law on derivations from `s` of finite mean size
meeting count conditions is at most the supremum of the objective over the flows from `s` meeting
them. -/
theorem sum_mul_expectedCountsUnder_le_iSup_flow {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (lin : G.ProdFun) :
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ → G.HasFiniteMeanSize μ →
      G.MeetsCountConditions a abar (G.expectedCountsUnder μ) →
      ((∑ R, ∑ p : G.Production R, lin R p * G.expectedCountsUnder μ R p : ℝ) : EReal) ≤
        ⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
          G.MeetsCountConditions a abar N},
          ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) := by
  intro μ _ hfin hmeets
  exact le_iSup₂ (f := fun N (_ : N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
    G.MeetsCountConditions a abar N}) =>
      ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) (G.expectedCountsUnder μ)
    ⟨conservesFlow_expectedCountsUnder μ hfin, hmeets⟩

/-- **The strictly positive flows approach the value.** If some strictly positive flow from `s`
meets the count conditions, the supremum of a linear objective over all the flows from `s` meeting
them is at most any bound on the objective over the strictly positive ones. -/
theorem iSup_flow_le_of_forall_pos {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    (lin : G.ProdFun) {X : EReal}
    (hN₁ : ∃ N₁ : G.ProdFun, (∀ R (p : G.Production R), 0 < N₁ R p) ∧
      G.ConservesFlow N₁ (Pi.single s 1) ∧ G.MeetsCountConditions a abar N₁)
    (hX : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) →
      G.ConservesFlow N (Pi.single s 1) → G.MeetsCountConditions a abar N →
      ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) ≤ X) :
    ⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N},
        ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) ≤ X := by
  obtain ⟨N₁, hN₁⟩ := hN₁
  refine iSup₂_le fun N hN => ?_
  have hcl := mem_closure_pos_flow_meets hN.1 hN.2 (N₁ := N₁) hN₁
  have hclosed : IsClosed {N : G.ProdFun |
      ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) ≤ X} :=
    isClosed_le (continuous_coe_real_ereal.comp (by fun_prop)) continuous_const
  exact hclosed.closure_subset_iff.2 (fun M hM => hX M hM.1 hM.2.1 hM.2.2) hcl

/-- **At a strictly positive flow the laws and the share vectors approach the value.** At an
admissible grammar with start `s`, if some strictly positive flow from `s` meets the count
conditions, with equality allowed, the supremum of a linear objective over the expected uses of the
probability laws of finite mean size meeting them equals its supremum over the flows from `s`
meeting them; so does its supremum over the expected uses of the share vectors at any admissible
charge, on either arm, whose expected uses meet them. -/
theorem iSup_expectedCountsUnder_eq_iSup_flow {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (lin : G.ProdFun)
    (hpos : ∃ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    (⨆ (μ : Measure (G.Derivation s)) (_ : IsProbabilityMeasure μ ∧ G.HasFiniteMeanSize μ ∧
        G.MeetsCountConditions a abar (G.expectedCountsUnder μ)),
        ((∑ R, ∑ p : G.Production R, lin R p * G.expectedCountsUnder μ R p : ℝ) : EReal)) =
      (⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N},
        ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) ∧
    ∀ (cut : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
      (⨆ (m : G.ProdFun) (_ : G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut γ' m s)),
          ((∑ R, ∑ p : G.Production R, lin R p * G.drawnUses cut γ' m s R p : ℝ) : EReal)) =
        (⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
          G.MeetsCountConditions a abar N},
          ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) := by
  refine ⟨le_antisymm (iSup₂_le fun μ hμ => ?_) (iSup_flow_le_of_forall_pos lin hpos ?_),
    fun cut γ' hadm' => le_antisymm (iSup₂_le fun m hm => ?_)
      (iSup_flow_le_of_forall_pos lin hpos ?_)⟩
  · have := hμ.1
    exact sum_mul_expectedCountsUnder_le_iSup_flow a abar lin μ hμ.1 hμ.2.1 hμ.2.2
  · intro N hN hflow hmeets
    obtain ⟨hm, hdr⟩ := drawnUses_countSystemShares hadm false isShareVector_equalShares hN hflow
    obtain ⟨hprob, hfin⟩ := (anchoredFlow_instances G s γ hadm false).2.2.1 _ hm
    have hq := expectedCountsUnder_shareLaw hadm false hm
    rw [hdr] at hq
    refine le_iSup₂_of_le (f := fun (μ : Measure (G.Derivation s)) (_ : IsProbabilityMeasure μ ∧
        G.HasFiniteMeanSize μ ∧ G.MeetsCountConditions a abar (G.expectedCountsUnder μ)) =>
        ((∑ R, ∑ p : G.Production R, lin R p * G.expectedCountsUnder μ R p : ℝ) : EReal))
      _ ⟨hprob, hfin, by rw [hq]; exact hmeets⟩ ?_
    rw [hq]
  · exact le_iSup₂ (f := fun N (_ : N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
      G.MeetsCountConditions a abar N}) =>
        ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) (G.drawnUses cut γ' m s)
      ⟨conservesFlow_drawnUses hadm' cut hm.1, hm.2⟩
  · intro N hN hflow hmeets
    obtain ⟨hm, hdr⟩ := drawnUses_countSystemShares hadm' cut isShareVector_equalShares hN hflow
    refine le_iSup₂_of_le (f := fun (m : G.ProdFun) (_ : G.IsShareVector m ∧
        G.MeetsCountConditions a abar (G.drawnUses cut γ' m s)) =>
        ((∑ R, ∑ p : G.Production R, lin R p * G.drawnUses cut γ' m s R p : ℝ) : EReal))
      _ ⟨hm, by rw [hdr]; exact hmeets⟩ ?_
    rw [hdr]

/-- **Attainment by a law.** At an admissible grammar with start `s`, some probability law on
derivations from `s` of finite mean size meeting count conditions attains the supremum of a linear
objective over the flows from `s` meeting them exactly when some such flow attaining it is
anchored at `𝟙_s`. Every anchored flow from `s` meeting them is the expected uses of the law at the
count-system shares of the flow, a gated closed share vector of the priced skeleton, at every
admissible charge and base share vector, on either arm. -/
theorem exists_law_eq_iSup_flow_iff {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (lin : G.ProdFun) :
    ((∃ μ : Measure (G.Derivation s), IsProbabilityMeasure μ ∧ G.HasFiniteMeanSize μ ∧
        G.MeetsCountConditions a abar (G.expectedCountsUnder μ) ∧
        ((∑ R, ∑ p : G.Production R, lin R p * G.expectedCountsUnder μ R p : ℝ) : EReal) =
          ⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
            G.MeetsCountConditions a abar N},
            ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) ↔
      ∃ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
          G.MeetsCountConditions a abar N},
        ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) =
          (⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
            G.MeetsCountConditions a abar N},
            ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) ∧
        G.IsAnchored N (Pi.single s 1)) ∧
    ∀ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N},
      G.IsAnchored N (Pi.single s 1) →
      ∀ (cut : Bool) (γ' m0 : G.ProdFun), G.IsAdmissibleGrammar s γ' → G.IsShareVector m0 →
        (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ' m0 N) ∧
        G.expectedCountsUnder (bif cut then
            G.cutRepricedMeasure γ' ((G.cutIf cut).countSystemShares γ' m0 N) s else
            G.repricedMeasure γ' ((G.cutIf cut).countSystemShares γ' m0 N) s) = N := by
  refine ⟨⟨fun ⟨μ, hprob, hfin, hmeets, hval⟩ => ?_, fun ⟨N, hN, hval, hNa⟩ => ?_⟩,
    fun N hN hNa cut γ' m0 hadm' hm0 =>
      ⟨(countSystemShares_of_anchored hadm' cut hm0 hN.1 hNa).2.1,
        expectedCountsUnder_arm_repricedMeasure_countSystemShares hadm' cut hm0 hN.1 hNa⟩⟩
  · have := hprob
    exact ⟨G.expectedCountsUnder μ, ⟨conservesFlow_expectedCountsUnder μ hfin, hmeets⟩,
      hval, isAnchored_expectedCountsUnder μ hfin⟩
  · have hgate := (countSystemShares_of_anchored hadm false isShareVector_equalShares hN.1
      hNa).2.1
    obtain ⟨hprob, hfin⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm false
      hgate
    have hq := expectedCountsUnder_arm_repricedMeasure_countSystemShares hadm false
      isShareVector_equalShares hN.1 hNa
    exact ⟨_, hprob, hfin, by rw [hq]; exact hN.2, by rw [hq]; exact hval⟩

/-- **The flows from `s` meeting count conditions are a polyhedron of linear programming.** Read on
the coordinates `⟨R, p⟩`, a vector conserves flow with root mass `𝟙_s` and meets the conditions
`(a_i, a_{i,0})` exactly when it lies in the polyhedron `{x ≥ 0 : A x = 𝟙_s, C x ≤ a_0}` with one
equality row per rule, `A_{R, ⟨T, q⟩} = [T = R] − c_q(R)` with `c_q(R)` the number of references of
`q` to `R`, and one inequality row per condition, `C_{i, ⟨R, p⟩} = a_i(p)`. -/
theorem conservesFlow_meets_iff_mem_feasibleSet (G : Skeleton V) (s : V) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (N : G.ProdFun) :
    (G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) ↔
      (fun x : (Σ R, G.Production R) => N x.1 x.2) ∈ BasicFeasibleSolution.feasibleSet
        (Matrix.of fun (R : V) (x : Σ R, G.Production R) =>
          (if x.1 = R then (1 : ℝ) else 0) - (G.mult x.1 x.2 R : ℝ))
        (Pi.single s 1) (Matrix.of fun (i : Fin k) (x : Σ R, G.Production R) => a i x.1 x.2)
        abar := by
  have hA : ∀ R, ((Matrix.of fun (R : V) (x : Σ R, G.Production R) =>
      (if x.1 = R then (1 : ℝ) else 0) - (G.mult x.1 x.2 R : ℝ)) *ᵥ
        fun x : (Σ R, G.Production R) => N x.1 x.2) R = G.ruleMass N R - G.countInflow N R := by
    intro R
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, ruleMass, countInflow]
    congr 1
    · rw [Finset.sum_eq_single R (fun T _ hT => by simp [hT]) (by simp)]
      simp
    · exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hC : ∀ i, ((Matrix.of fun (i : Fin k) (x : Σ R, G.Production R) => a i x.1 x.2) *ᵥ
      fun x : (Σ R, G.Production R) => N x.1 x.2) i =
        ∑ R, ∑ p : G.Production R, a i R p * N R p := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma]
  constructor
  · rintro ⟨hflow, hmeets⟩
    refine ⟨fun x => hflow.count_nonneg x.1 x.2, funext fun R => ?_, fun i => ?_⟩
    · rw [hA, hflow.balance R]
      ring
    · rw [hC]
      exact hmeets i
  · rintro ⟨hnn, hAx, hCx⟩
    refine ⟨⟨fun R p => hnn ⟨R, p⟩, fun R => ?_, fun R => ?_⟩, fun i => ?_⟩
    · by_cases h : R = s
      · subst h
        simp
      · simp [h]
    · have := congrFun hAx R
      rw [hA] at this
      linarith
    · have := hCx i
      rwa [hC] at this

/-- **A vertex attains a finite value.** If some flow from `s` meets count conditions
`(a_i, a_{i,0})_{i < k}` and the supremum of a linear objective over these flows is below `⊤`,
it is attained at an extreme point of the polyhedron of these flows, with at most `|V| + k`
positive entries. -/
theorem exists_mem_extremePoints_flow_eq_iSup (G : Skeleton V) (s : V) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (lin : G.ProdFun)
    (hne : {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
      G.MeetsCountConditions a abar N}.Nonempty)
    (hval : (⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N},
        ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) < ⊤) :
    ∃ N ∈ Set.extremePoints ℝ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N},
      ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) =
        (⨆ N ∈ {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
          G.MeetsCountConditions a abar N},
          ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) ∧
      (Finset.univ.filter fun x : Σ R, G.Production R => 0 < N x.1 x.2).card ≤
        Fintype.card V + k := by
  set P := {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧
    G.MeetsCountConditions a abar N} with hPdef
  set v := ⨆ N ∈ P, ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) with hvdef
  set e : G.ProdFun ≃ₗ[ℝ] ((Σ R, G.Production R) → ℝ) :=
    (LinearEquiv.piCurry ℝ fun (R : V) (_ : G.Production R) => ℝ).symm with he
  have he_apply : ∀ N : G.ProdFun, e N = fun x : (Σ R, G.Production R) => N x.1 x.2 :=
    fun _ => rfl
  set F := BasicFeasibleSolution.feasibleSet
    (Matrix.of fun (R : V) (x : Σ R, G.Production R) =>
      (if x.1 = R then (1 : ℝ) else 0) - (G.mult x.1 x.2 R : ℝ))
    (Pi.single s 1) (Matrix.of fun (i : Fin k) (x : Σ R, G.Production R) => a i x.1 x.2)
    abar with hF
  have hmem : ∀ N, N ∈ P ↔ e N ∈ F := fun N => by
    rw [he_apply]
    exact conservesFlow_meets_iff_mem_feasibleSet G s a abar N
  have himage : e '' P = F := by
    ext y
    refine ⟨fun ⟨N, hN, hy⟩ => hy ▸ (hmem N).1 hN, fun hy => ⟨e.symm y, (hmem _).2 ?_, by simp⟩⟩
    simpa using hy
  set w : (Σ R, G.Production R) → ℝ := fun x => lin x.1 x.2 with hw
  have hdot : ∀ N : G.ProdFun, w ⬝ᵥ e N = ∑ R, ∑ p : G.Production R, lin R p * N R p := by
    intro N
    simp only [dotProduct, Fintype.sum_sigma, hw, he_apply]
  obtain ⟨N₀, hN₀⟩ := hne
  have hle : ∀ N ∈ P, ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal) ≤ v :=
    fun N hN => le_iSup₂ (f := fun N (_ : N ∈ P) =>
      ((∑ R, ∑ p : G.Production R, lin R p * N R p : ℝ) : EReal)) N hN
  have hbot : v ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle N₀ hN₀)
  have hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' F) := by
    refine ⟨v.toReal, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← himage] at hy
    obtain ⟨N, hN, rfl⟩ := hy
    have := hle N hN
    rw [← EReal.coe_toReal hval.ne hbot, EReal.coe_le_coe_iff] at this
    simpa only [hdot] using this
  obtain ⟨x, hx, hmax, hcard⟩ := BasicFeasibleSolution.exists_mem_extremePoints_isMaxOn_card_pos_le
    _ _ _ _ w (show F.Nonempty by rw [← himage]; exact Set.image_nonempty.2 ⟨N₀, hN₀⟩) hbdd
  have hx' : x ∈ Set.extremePoints ℝ F := hx
  have hmax' : IsMaxOn (fun y => w ⬝ᵥ y) F x := hmax
  rw [← himage, ← image_extremePoints] at hx'
  obtain ⟨N, hN, rfl⟩ := hx'
  refine ⟨N, hN, le_antisymm (hle N hN.1) (iSup₂_le fun M hM => ?_), ?_⟩
  · have : w ⬝ᵥ e M ≤ w ⬝ᵥ e N := hmax' ((hmem M).1 hM)
    rw [hdot, hdot] at this
    exact EReal.coe_le_coe_iff.2 this
  · rw [Fintype.card_fin] at hcard
    exact hcard

end Skeleton

end PricedGrammars
