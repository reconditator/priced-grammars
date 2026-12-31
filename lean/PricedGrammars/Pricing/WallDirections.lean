/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Pricing.LocalReadOffLimits

/-!
# Wall directions and critical components at a rule

Let `Q` be a table on a finite skeleton and `R` a rule from which a cyclic component `C` of block
radius one is reachable. A wall direction `y` for `C` at `R` is the right Perron vector of the block
on `C`, zero at the reachable rules that do not reach `C`, and fixed by `M_Q` at the remaining
reachable rules, which reach `C` through subcritical blocks. This module proves that such a
direction exists when `Q` is strictly positive on the rules reachable from `R` and the blocks
between `R` and `C` are subcritical, and orders the critical components reachable from `R`. The
convergence of the read-off share vectors at `R` to the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)` is in `PricedGrammars.Pricing.ReducibleWallHull`.

## Main results

* `Skeleton.exists_wallDirection_of_subcritical_between` — a wall direction for a cyclic component
  `C` reachable from `R` exists when the components between `R` and `C` (reachable from `R`,
  reaching `C`, outside `C`) have block radius below one, at `Q` strictly positive on the rules
  reachable from `R`: the resolvent of those blocks applied to the Perron vector of `C`. The
  components reachable from `R` that do not reach `C` are not constrained, so other critical
  components may sit beside `C`.
* `Skeleton.exists_wallDirection` — the special case where every reachable component neither
  `C` nor below it has block radius below one.
* `Skeleton.exists_maximal_critical_reaching`, `Skeleton.componentRadius_lt_one_of_unique_maximal` —
  every critical component reachable from `R` is reached by a maximal one; at nonnegative rows, when
  `C` is the only maximal one and every reachable block has radius at most one, the reachable blocks
  that are neither `C` nor below it are subcritical.
* `Skeleton.spectralRadius_blockOn_meanMatrix_lt_one` — a set of reachable rules closed under
  components, all of block radius below one, has a block of spectral radius below one when `Q` is
  strictly positive on it.

## Modeling decisions

* A wall direction is written out as three conditions on the rules reachable from `R` (a right
  Perron vector on `C`, zero where `C` is not reachable, `y = M_Q y` elsewhere); on a subcritical
  block the last condition determines `y` from its values below.
* Reachability is `Relation.ReflTransGen` of `Condensation.Refs`, the rule itself included; "below
  `C`" is reachability along a nonempty path from a rule of `C`.

## Scope

* No limit of read-offs is proved here.
* Strict positivity of `Q` is assumed where a statement names it.

-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The block radius of an acyclic component is zero**, at nonnegative rows. -/
theorem componentRadius_component_eq_zero_of_isAcyclicComponent {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {T : V}
    (hT : Condensation.IsAcyclicComponent G T) :
    (G.meanMatrix Q).componentRadius (Condensation.component G T) = 0 := by
  rw [hT.1, Matrix.componentRadius_singleton (G.meanMatrix_nonneg hQ), meanMatrix_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have : G.mult T q T = 0 := by
    by_contra h
    exact hT.2 ⟨q, h⟩
  simp [this]

/-- **A union of subcritical components below a rule has a subcritical block.** Let `E` be a set
of rules reachable from `R`, closed under components, on whose rules `Q` is strictly positive and
whose components all have block radius below one. Then the block of `M_Q` on `E` has spectral
radius below one. -/
theorem spectralRadius_blockOn_meanMatrix_lt_one {Q : G.ProdFun} {R : V} {E : Finset V}
    (hED : E ⊆ Condensation.downClosure G R)
    (hEcomp : ∀ T ∈ E, ∀ S ∈ Condensation.component G T, S ∈ E)
    (hQ : ∀ T ∈ E, ∀ p : G.Production T, 0 < Q T p)
    (hrad : ∀ T ∈ E, (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1) :
    spectralRadius ℂ (((G.meanMatrix Q).blockOn (E : Set V)).map Complex.ofReal) < 1 := by
  classical
  have hV : Nonempty V := ⟨R⟩
  obtain ⟨W, hW, hWs⟩ := G.exists_isPositiveLaw_isSubcriticalLaw
  set Q'' : G.ProdFun := fun T q => if T ∈ E then Q T q else W T q with hQ''def
  have hQ'' : G.IsPositiveLaw Q'' := fun T q => by
    by_cases hT : T ∈ E
    · simp only [hQ''def, if_pos hT]; exact hQ T hT q
    · simp only [hQ''def, if_neg hT]; exact hW T q
  have hrowE : ∀ T ∈ E, Q'' T = Q T := fun T hT => by funext q; simp only [hQ''def, if_pos hT]
  have hWrad : (G.meanMatrix W).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 hWs
  have hD := PoweredDivergence.componentRadius_downClosure_lt_one (β := 1) (s := R) hQ''
    (fun C hC ⟨T, hTC, _⟩ => by
      rw [poweredMatrix_one]
      by_cases hTE : T ∈ E
      · have hCE : ∀ S ∈ C, Q'' S = Q S := fun S hS => hrowE S (hEcomp T hTE S (by
          rw [CensusShape.component_eq_of_mem_cycComponents hC hTC]; exact hS))
        rw [Matrix.componentRadius_eq, blockOn_meanMatrix_congr_of_eqOn hCE,
          ← Matrix.componentRadius_eq, ← CensusShape.component_eq_of_mem_cycComponents hC hTC]
        exact hrad T hTE
      · have hCW : ∀ S ∈ C, Q'' S = W S := fun S hS => by
          have hSE : S ∉ E := fun hSE => hTE (hEcomp S hSE T (by
            rw [CensusShape.component_eq_of_mem_cycComponents hC hS]; exact hTC))
          funext q; simp only [hQ''def, if_neg hSE]
        rw [Matrix.componentRadius_eq, blockOn_meanMatrix_congr_of_eqOn hCW,
          ← Matrix.componentRadius_eq]
        exact lt_of_le_of_lt (Matrix.componentRadius_le_realRadius
          (G.meanMatrix_nonneg fun T q => (hW T q).le) C) hWrad)
  rw [poweredMatrix_one, Matrix.componentRadius_eq, Matrix.realRadius_lt_one_iff] at hD
  rw [← blockOn_meanMatrix_congr_of_eqOn hrowE,
    ← Matrix.blockOn_blockOn_of_subset _ (Finset.coe_subset.2 hED)]
  exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le (fun i j => by
    by_cases hi : i ∈ (Condensation.downClosure G R : Set V)
    · by_cases hj : j ∈ (Condensation.downClosure G R : Set V)
      · rw [Matrix.blockOn_of_mem hi hj]
        exact G.meanMatrix_nonneg (fun T q => (hQ'' T q).le) i j
      · rw [Matrix.blockOn_of_notMem_right hj]
    · rw [Matrix.blockOn_of_notMem_left hi]) _) hD

/-- Membership in the down-closure of `R` is reachability from `R`, `R` included. -/
theorem mem_downClosure_iff_reflTransGen {R T : V} :
    T ∈ Condensation.downClosure G R ↔ Relation.ReflTransGen (Condensation.Refs G) R T := by
  rw [Condensation.mem_downClosure, Relation.reflTransGen_iff_eq_or_transGen]
  rfl

/-- A rule strictly below a cyclic component `C` that reaches `C` back lies in `C`. -/
theorem mem_of_reach_of_reflTransGen_mem {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {S₀ S S₁ : V} (hS₀ : S₀ ∈ C)
    (h₀ : Condensation.ReachByStep G S₀ S) (h₁ : Relation.ReflTransGen (Condensation.Refs G) S S₁)
    (hS₁ : S₁ ∈ C) : S ∈ C := by
  rw [← CensusShape.component_eq_of_mem_cycComponents hC hS₀] at hS₁ ⊢
  rw [Condensation.mem_component_iff] at hS₁ ⊢
  refine Or.inr ⟨h₀, ?_⟩
  rcases hS₁ with rfl | ⟨-, h⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h₁ with h | h
    · subst h; exact h₀
    · exact h
  · exact Relation.TransGen.trans_right h₁ h

/-- **A wall direction for one component exists when only the rules between `R` and `C` are
asked to be subcritical.** Let `Q` be strictly positive on the rules reachable from `R`, `C` a
cyclic component reachable from `R`, and every component between `R` and `C` (reachable from
`R`, reaching `C`, outside `C`) of block radius below one. Then a wall direction for `C` exists:
a right Perron vector of the block on `C`, zero where `C` is not reachable, fixed by `M_Q` at the
other rules that reach `C`. Components reachable from `R` that do not reach `C` are not
constrained (other critical components may sit beside `C`). -/
theorem exists_wallDirection_of_subcritical_between {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V}
    (hRC : ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsubU : ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1) :
    ∃ y : V → ℝ, G.IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y T = (G.meanMatrix Q *ᵥ y) T := by
  classical
  set D := Condensation.downClosure G R with hDdef
  obtain ⟨S₀, hS₀C, hRS₀⟩ := hRC
  have hCD : C ⊆ D := fun S hS =>
    mem_downClosure_of_mem_cycComponents hC hS₀C (mem_downClosure_iff_reflTransGen.2 hRS₀) hS
  set Q' : G.ProdFun := fun T q => if T ∈ D then Q T q else 1 with hQ'def
  have hQ' : G.IsPositiveLaw Q' := fun T q => by
    by_cases hT : T ∈ D
    · simp only [hQ'def, if_pos hT]; exact hQ T hT q
    · simp only [hQ'def, if_neg hT]; exact one_pos
  have hrow : ∀ T ∈ C, Q' T = Q T := fun T hT => by
    funext q; simp only [hQ'def, if_pos (hCD hT)]
  have hv : G.IsRightPerronVectorOn Q C (G.rightPerronVector Q' C) := by
    rw [← isRightPerronVectorOn_congr_of_eqOn hrow]
    exact isRightPerronVectorOn_rightPerronVector hQ' hC
  set v := G.rightPerronVector Q' C with hvdef
  set M := G.meanMatrix Q with hMdef
  set U := D.filter (fun T => T ∉ C ∧ ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S)
    with hUdef
  have hmemU : ∀ T, T ∈ U ↔ T ∈ D ∧ T ∉ C ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S := fun T => by
    rw [hUdef, Finset.mem_filter]
  have hUD : U ⊆ D := Finset.filter_subset _ _
  have hUcomp : ∀ T ∈ U, ∀ S ∈ Condensation.component G T, S ∈ U := by
    intro T hT S hS
    obtain ⟨hTD, hTC, S₁, hS₁, h₁⟩ := (hmemU T).1 hT
    rw [Condensation.mem_component_iff] at hS
    rcases hS with rfl | ⟨hTS, hST⟩
    · exact hT
    refine (hmemU S).2 ⟨mem_downClosure_iff_reflTransGen.2
      ((mem_downClosure_iff_reflTransGen.1 hTD).trans hTS.to_reflTransGen), fun hSC => ?_,
      ⟨S₁, hS₁, hST.to_reflTransGen.trans h₁⟩⟩
    exact hTC (mem_of_reach_of_reflTransGen_mem hC hSC hST hTS.to_reflTransGen hSC)
  have hρU := spectralRadius_blockOn_meanMatrix_lt_one hUD hUcomp (fun T hT => hQ T (hUD hT))
    (fun T hT => hsubU T (hUD hT) ((hmemU T).1 hT).2.1 ((hmemU T).1 hT).2.2)
  set h : V → ℝ := fun T => ∑ S ∈ C, M T S * v S with hhdef
  set x := (M.blockOn (U : Set V)).neumannSolve h with hxdef
  have hxaff := Matrix.neumannSolve_affine hρU h
  set y : V → ℝ := fun T => if T ∈ C then v T else if T ∈ U then x T else 0 with hydef
  have hCU : ∀ T ∈ U, T ∉ C := fun T hT => ((hmemU T).1 hT).2.1
  refine ⟨y, ⟨fun T hT => ?_, fun T hT => ?_⟩, fun T hT hreach => ?_, fun T hT hreach hTC => ?_⟩
  · simp only [hydef, if_pos hT]; exact hv.1 T hT
  · rw [show y T = v T by simp only [hydef, if_pos hT], ← hv.2 T hT]
    exact Finset.sum_congr rfl fun S hS => by simp only [hydef, if_pos hS]
  · have hTC : T ∉ C := fun hTC => hreach ⟨T, hTC, Relation.ReflTransGen.refl⟩
    have hTU : T ∉ U := fun hTU => hreach ((hmemU T).1 hTU).2.2
    simp only [hydef, if_neg hTC, if_neg hTU]
  · have hTU : T ∈ U := (hmemU T).2 ⟨mem_downClosure_iff_reflTransGen.2 hT, hTC, hreach⟩
    have h1 : y T = h T + ∑ S ∈ U, M T S * x S := by
      have := congrFun hxaff T
      rw [Pi.add_apply, ← hxdef, Matrix.blockOn_mulVec_apply_of_mem M U x hTU] at this
      simp only [hydef, if_neg hTC, if_pos hTU]
      exact this
    rw [h1, Matrix.mulVec, dotProduct]
    have hsplit : ∀ S, M T S * y S =
        (if S ∈ C then M T S * v S else 0) + (if S ∈ U then M T S * x S else 0) := fun S => by
      by_cases hSC : S ∈ C
      · have hSU : S ∉ U := fun hSU => hCU S hSU hSC
        simp only [hydef, if_pos hSC, if_neg hSU, add_zero]
      · by_cases hSU : S ∈ U
        · simp only [hydef, if_neg hSC, if_pos hSU, zero_add]
        · simp only [hydef, if_neg hSC, if_neg hSU, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun S _ => hsplit S, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]

/-- **A wall direction exists** at a rule `R` for a cyclic component `C` reachable from it, when `Q`
is strictly positive on the rules reachable from `R` and every reachable component that is neither
`C` nor below it has block radius below one: a right Perron vector of the block on `C`, zero where
`C` is not reachable, fixed by `M_Q` at the other rules that reach `C`. -/
theorem exists_wallDirection {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V}
    (hRC : ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsub : ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1) :
    ∃ y : V → ℝ, G.IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y T = (G.meanMatrix Q *ᵥ y) T :=
  exists_wallDirection_of_subcritical_between hC hRC hQ fun T hT hTC ⟨_, hS₁, h₁⟩ =>
    hsub T hT hTC fun ⟨_, hS, h⟩ => hTC (mem_of_reach_of_reflTransGen_mem hC hS h h₁ hS₁)

/-- **Every critical component reachable from `R` is reached by a maximal one.** Among the cyclic
components of block radius one reachable from `R`, a component `K` is reached by one that no other
such component reaches. -/
theorem exists_maximal_critical_reaching {Q : G.ProdFun} {R : V} {K : Finset V}
    (hK : K ∈ Condensation.cycComponents G) (hK1 : (G.meanMatrix Q).componentRadius K = 1)
    (hRK : ∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs G) R T) :
    ∃ K' : Finset V, ((K' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius K' = 1) ∧
      (∃ T ∈ K', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C', (C' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C' = 1) →
        (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) → C' ≠ K' →
        ¬ ∃ T ∈ C', ∃ T' ∈ K', Relation.ReflTransGen (Condensation.Refs G) T T') ∧
      ∃ T ∈ K', ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T' := by
  classical
  set S := (Condensation.cycComponents G).filter (fun K' =>
    (G.meanMatrix Q).componentRadius K' = 1 ∧
      (∃ T ∈ K', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∃ T ∈ K', ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') with hSdef
  have hKS : K ∈ S := by
    obtain ⟨T, hT, hRT⟩ := hRK
    exact Finset.mem_filter.2 ⟨hK, hK1, ⟨T, hT, hRT⟩, T, hT, T, hT, Relation.ReflTransGen.refl⟩
  obtain ⟨K', hK'S, hmax⟩ := S.exists_max_image
    (fun K' => (K'.biUnion (Condensation.downClosure G)).card) ⟨K, hKS⟩
  obtain ⟨hK'c, hK'1, hRK', a, ha, b, hb, hab⟩ := Finset.mem_filter.1 hK'S
  have hreachK' : ∀ i ∈ K', ∀ j ∈ K', Relation.ReflTransGen (Condensation.Refs G) i j :=
    fun i hi j hj => (PoweredComponent.reach_of_mem_cycComponents hK'c hi hj).to_reflTransGen
  refine ⟨K', ⟨⟨hK'c, hK'1⟩, hRK', fun C' hC' hRC' hne ⟨T, hT, T', hT', hTT'⟩ => ?_⟩,
    a, ha, b, hb, hab⟩
  have hC'S : C' ∈ S := Finset.mem_filter.2 ⟨hC'.1, hC'.2, hRC',
    T, hT, b, hb, hTT'.trans ((hreachK' T' hT' a ha).trans hab)⟩
  have hTK' : T ∉ K' := fun hTK' => hne (by
    rw [← CensusShape.component_eq_of_mem_cycComponents hC'.1 hT,
      CensusShape.component_eq_of_mem_cycComponents hK'c hTK'])
  have hsub : K'.biUnion (Condensation.downClosure G) ⊂
      C'.biUnion (Condensation.downClosure G) := by
    refine Finset.ssubset_iff_of_subset (fun X hX => ?_) |>.2 ⟨T, ?_, fun hX => ?_⟩
    · obtain ⟨c, hc, hX⟩ := Finset.mem_biUnion.1 hX
      exact Finset.mem_biUnion.2 ⟨T, hT, mem_downClosure_iff_reflTransGen.2
        (hTT'.trans ((hreachK' T' hT' c hc).trans (mem_downClosure_iff_reflTransGen.1 hX)))⟩
    · exact Finset.mem_biUnion.2 ⟨T, hT, mem_downClosure_iff_reflTransGen.2
        Relation.ReflTransGen.refl⟩
    · obtain ⟨c, hc, hX⟩ := Finset.mem_biUnion.1 hX
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 (mem_downClosure_iff_reflTransGen.1 hX)
        with h | h
      · exact hTK' (h ▸ hc)
      · exact hTK' (mem_of_reach_of_reflTransGen_mem hK'c hc h hTT' hT')
  exact absurd (hmax C' hC'S) (not_le.2 (Finset.card_lt_card hsub))

/-- **One maximal critical component: the other reachable blocks not below it are subcritical.**
At nonnegative rows, at a rule `R` for which `C` is the only maximal critical component, if every
component reachable from `R` has block radius at most one, then every component reachable from
`R`, other than `C` and not below `C`, has block radius below one. -/
theorem componentRadius_lt_one_of_unique_maximal {Q : G.ProdFun}
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) {R : V} {C : Finset V}
    (huniq : ∀ C', ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') → C' = C)
    (hle : ∀ T ∈ Condensation.downClosure G R,
      (G.meanMatrix Q).componentRadius (Condensation.component G T) ≤ 1) :
    ∀ T ∈ Condensation.downClosure G R, T ∉ C → (¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 := by
  intro T hTD hTC hTb
  by_cases hac : Condensation.IsAcyclicComponent G T
  · rw [componentRadius_component_eq_zero_of_isAcyclicComponent hQ hac]
    exact one_pos
  refine lt_of_le_of_ne (hle T hTD) fun h1 => ?_
  have hK : Condensation.component G T ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents _ _).2 ⟨T, hac, rfl⟩
  have hTK : T ∈ Condensation.component G T :=
    (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl)
  obtain ⟨K', hmax, a, ha, b, hb, hab⟩ := exists_maximal_critical_reaching hK h1
    ⟨T, hTK, mem_downClosure_iff_reflTransGen.1 hTD⟩
  rw [huniq K' hmax] at ha
  have hbT : Relation.ReflTransGen (Condensation.Refs G) b T := by
    rcases (Condensation.mem_component_iff _ _ _).1 hb with rfl | ⟨-, h⟩
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 (hab.trans hbT) with h | h
  · exact hTC (h ▸ ha)
  · exact hTb ⟨a, ha, h⟩

end Skeleton

end PricedGrammars
