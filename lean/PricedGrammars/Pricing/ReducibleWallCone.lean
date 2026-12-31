/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Charge.ChargedPruning
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.ReducibleWallHullApproach
import PricedGrammars.Pricing.WallDirections

/-!
# Nonnegative invariant vectors below a rule and the wall directions, at spectral radius at most one

Let `Q` be a strictly positive table on a finite skeleton with `ρ(M_Q) ≤ 1`, `R` a rule, and `𝒞` the
critical components maximal for `R` (reachable from `R`, reached by no other critical component
reachable from `R`), each with a wall direction `y C` (the right Perron vector of the block on `C`,
zero where `C` is not reachable, fixed by `M_Q` at every rule reachable from `R`). Every vector `z`
that is nonnegative and fixed by `M_Q` at every rule reachable from `R` is, on those rules, a
nonnegative combination `Σ_C c_C y C` of the wall directions, and conversely every such combination
is nonnegative and fixed there: on the rules reachable from `R` the two sets coincide. For such a
`z` positive at `R`, when `Q` is also proper, the skeleton productive, the charge positive and `𝒞`
nonempty, its wall share at `R` is a limit of read-offs along proper subcritical laws converging to
`Q` (with `Skeleton.exists_invariant_direction_of_mapClusterPt_chartInv`, every limit point is the
wall share of such a combination).

## Main results

* `PricedGrammars.Skeleton.exists_eq_sum_wallDirection_of_mulVec_eq` — every `z ≥ 0` with
  `z = M_Q z` at every rule reachable from `R` equals `Σ_{C ∈ 𝒞} c_C y C` there, with `c ≥ 0`;
  `Q` strictly positive, `ρ(M_Q) ≤ 1`, `𝒞` the maximal critical components for `R`.
* `PricedGrammars.Skeleton.nonneg_and_mulVec_eq_iff_exists_eq_sum_wallDirection` — on the rules
  reachable from `R`, `z` is nonnegative and `M_Q`-fixed iff it is `Σ_{C ∈ 𝒞} c_C y C` with
  `c ≥ 0`; same hypotheses.
* `PricedGrammars.Skeleton.exists_tendsto_chartInv_of_mulVec_eq` — conversely, for such a `z`
  with `z(R) > 0`, its wall share at `R` is the limit of the read-offs along some sequence of
  proper subcritical laws converging to `Q`; `Q` proper as well, the skeleton productive,
  a positive charge, `𝒞` nonempty.

## Modeling decisions

* The hypotheses on `Q`, `𝒞` and `y` are those of
  `Skeleton.exists_invariant_direction_of_mapClusterPt_chartInv`; properness of `Q` is not used
  in the cone theorem, only in the converse (through
  `Skeleton.exists_tendsto_chartInv_of_mem_convexHull`).
* The read-off share vectors are `Skeleton.chartInv`, which carry the factor `n_R`; the wall share
  carries it too.
* "Invariant" means fixed by `M_Q` at every rule reachable from `R` (the down-closure of `R`);
  values elsewhere are not read.

## Scope

* Finite skeletons only; `Q` strictly positive at every rule.
* The proof uses the left Perron vector of each maximal critical block (a nonnegative invariant
  vector carries no mass out of a critical block) and the gap of every subcritical block.
* That each `y C` spans an extremal ray of the cone is not stated.

## Tags

wall, critical component, Perron vector, invariant vector, cone
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **Zero passes down the references.** Let the rows of `Q` be strictly positive on a set `U`
closed under references, and `z` nonnegative and fixed by `M_Q` on `U`. If `z` vanishes at a rule
`T` of `U`, it vanishes at every rule reached from `T`. -/
private theorem eq_zero_of_reflTransGen_refs_of_mulVec_eq {Q : G.ProdFun} {U : Finset V}
    (hQ : ∀ T ∈ U, ∀ p : G.Production T, 0 < Q T p)
    (hU : ∀ T ∈ U, ∀ S, Condensation.Refs G T S → S ∈ U) {z : V → ℝ} (hz0 : ∀ T ∈ U, 0 ≤ z T)
    (hzM : ∀ T ∈ U, z T = (G.meanMatrix Q *ᵥ z) T) {T : V} (hT : T ∈ U) (h0 : z T = 0) {S : V}
    (hTS : Relation.ReflTransGen (Condensation.Refs G) T S) : z S = 0 := by
  induction hTS using Relation.ReflTransGen.head_induction_on with
  | refl => exact h0
  | @head T T' h _ ih =>
    refine ih (hU T hT T' h) ?_
    have hpos : 0 < G.meanMatrix Q T T' := meanMatrix_pos_of_refs_of_forall_pos (hQ T hT) h
    have hterm : ∀ x, 0 ≤ G.meanMatrix Q T x * z x := fun x => by
      by_cases h : G.meanMatrix Q T x = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (meanMatrix_apply_nonneg_of_forall_nonneg (fun q => (hQ T hT q).le) x)
          (hz0 x (hU T hT x (refs_of_meanMatrix_ne_zero h)))
    have hsum : ∑ x, G.meanMatrix Q T x * z x = 0 := by
      rw [show ∑ x, G.meanMatrix Q T x * z x = (G.meanMatrix Q *ᵥ z) T from rfl, ← hzM T hT, h0]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hterm x).1 hsum T' (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'

/-- **An invariant vector vanishes below a critical component.** Let `Q` be strictly positive,
`U` a set closed under references, `z` nonnegative and fixed by `M_Q` on `U`, and `C` a cyclic
component of block radius one meeting `U` at a rule `T`. Then `z` vanishes at every rule outside
`C` reached from `T`. -/
private theorem eq_zero_of_reach_critical_of_mulVec_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {U : Finset V} (hU : ∀ T ∈ U, ∀ S, Condensation.Refs G T S → S ∈ U) {z : V → ℝ}
    (hz0 : ∀ T ∈ U, 0 ≤ z T) (hzM : ∀ T ∈ U, z T = (G.meanMatrix Q *ᵥ z) T) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hrad : (G.meanMatrix Q).componentRadius C = 1)
    {T : V} (hT : T ∈ C) (hTU : T ∈ U) {S : V}
    (hTS : Relation.ReflTransGen (Condensation.Refs G) T S) (hS : S ∉ C) : z S = 0 := by
  set M := G.meanMatrix Q with hMdef
  have hM0 : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun T p => (hQ T p).le
  have hUreach : ∀ a b, a ∈ U → Relation.ReflTransGen (Condensation.Refs G) a b → b ∈ U :=
    fun a b ha hab => (Relation.reflTransGen_iff_eq_or_transGen.1 hab).elim (fun h => h ▸ ha)
      (Condensation.mem_of_reach_of_reachClosed G (fun T hT p S hp => hU T hT S ⟨p, hp⟩) ha)
  have hCU : ∀ T' ∈ C, T' ∈ U := fun T' hT' => by
    rw [← CensusShape.component_eq_of_mem_cycComponents hC hT] at hT'
    exact hUreach T T' hTU (CensusShape.reflTransGen_of_mem_comp' hT')
  have hterm : ∀ T ∈ U, ∀ S, 0 ≤ M T S * z S := fun T hT S => by
    by_cases h : M T S = 0
    · rw [h, zero_mul]
    · obtain ⟨p, -, hp⟩ := (G.meanMatrix_pos_iff (fun T p => (hQ T p).le) T S).1
        (lt_of_le_of_ne (hM0 T S) (Ne.symm h))
      exact mul_nonneg (hM0 T S) (hz0 S (hU T hT S ⟨p, hp⟩))
  -- a nonnegative invariant vector carries no mass out of the critical component
  have hout : ∀ T ∈ C, ∀ S ∉ C, Condensation.Refs G T S → z S = 0 := by
    intro T hT S hS hTS
    obtain ⟨u, hu0, hu⟩ := exists_isLeftPerronVectorOn hQ hC
    have hmv : ∀ T, (M *ᵥ z) T = ∑ S, M T S * z S := fun T => rfl
    have hsplit : ∀ T' ∈ C, z T' = ∑ S' ∈ C, M T' S' * z S' +
        ∑ S' ∈ Finset.univ.filter (· ∉ C), M T' S' * z S' := fun T' hT' => by
      rw [hzM T' (hCU T' hT'), hmv, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (· ∈ C)]
      congr 1
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    have hleft : ∑ T' ∈ C, u T' * ∑ S' ∈ C, M T' S' * z S' = ∑ S' ∈ C, u S' * z S' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [show ∑ T' ∈ C, u T' * (M T' S' * z S') = (∑ T' ∈ C, u T' * M T' S') * z S' by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, hu S' hS', hrad,
        one_mul]
    have hrest : ∑ T' ∈ C, u T' * ∑ S' ∈ Finset.univ.filter (· ∉ C), M T' S' * z S' = 0 := by
      have htot : ∑ T' ∈ C, u T' * z T' = ∑ T' ∈ C, u T' * ∑ S' ∈ C, M T' S' * z S' +
          ∑ T' ∈ C, u T' * ∑ S' ∈ Finset.univ.filter (· ∉ C), M T' S' * z S' := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun T' hT' => by rw [← mul_add, ← hsplit T' hT']
      rw [hleft] at htot
      linarith
    have hnn : ∀ T' ∈ C, 0 ≤ u T' * ∑ S' ∈ Finset.univ.filter (· ∉ C), M T' S' * z S' :=
      fun T' hT' => mul_nonneg (hu0 T' hT').le
        (Finset.sum_nonneg fun S' _ => hterm T' (hCU T' hT') S')
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrest T hT
    have h0' := (mul_eq_zero.1 h0).resolve_left (hu0 T hT).ne'
    have hS0 := (Finset.sum_eq_zero_iff_of_nonneg fun S' _ => hterm T (hCU T hT) S').1 h0'
      S (by simp [hS])
    have hpos : 0 < M T S := by
      obtain ⟨p, hp⟩ := hTS
      exact (G.meanMatrix_pos_iff (fun T p => (hQ T p).le) T S).2 ⟨p, hQ T p, hp⟩
    exact (mul_eq_zero.1 hS0).resolve_left hpos.ne'
  have key : S ∈ C ∨ z S = 0 := by
    clear hS
    induction hTS with
    | refl => exact Or.inl hT
    | @tail b c hab hbc ih =>
      rcases ih with hb | hb
      · by_cases hcC : c ∈ C
        · exact Or.inl hcC
        · exact Or.inr (hout b hb c hcC hbc)
      · exact Or.inr (eq_zero_of_reflTransGen_refs_of_mulVec_eq (fun T _ p => hQ T p) hU hz0 hzM
          (hUreach T b hTU hab) hb (Relation.ReflTransGen.single hbc))
  exact key.resolve_left hS

/-- **On a critical component an invariant vector is a multiple of the Perron vector.** Let `Q` be
strictly positive, `U` a set closed under references, `z` nonnegative and fixed by `M_Q` on `U`,
and `C ⊆ U` a cyclic component of block radius one with a right Perron vector `y` of its block.
Then `z = t·y` on `C` for some `t ≥ 0`. -/
private theorem exists_eq_mul_on_critical_component_of_mulVec_eq {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {U : Finset V}
    (hU : ∀ T ∈ U, ∀ S, Condensation.Refs G T S → S ∈ U) {z : V → ℝ} (hz0 : ∀ T ∈ U, 0 ≤ z T)
    (hzM : ∀ T ∈ U, z T = (G.meanMatrix Q *ᵥ z) T) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hrad : (G.meanMatrix Q).componentRadius C = 1)
    (hCU : C ⊆ U) {y : V → ℝ} (hy : G.IsRightPerronVectorOn Q C y) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ T ∈ C, z T = t * y T := by
  have hblock : ∀ T ∈ C, ∑ S ∈ C, G.meanMatrix Q T S * z S = z T := fun T hT => by
    rw [hzM T (hCU hT), show (G.meanMatrix Q *ᵥ z) T = ∑ S, G.meanMatrix Q T S * z S from rfl,
      ← Finset.sum_subset (Finset.subset_univ C)]
    intro S _ hS
    by_cases h : G.meanMatrix Q T S = 0
    · rw [h, zero_mul]
    · have hnn := fun T p => (hQ T p).le
      obtain ⟨p, -, hp⟩ := (G.meanMatrix_pos_iff hnn T S).1
        (lt_of_le_of_ne (G.meanMatrix_nonneg hnn T S) (Ne.symm h))
      rw [eq_zero_of_reach_critical_of_mulVec_eq hQ hU hz0 hzM hC hrad hT (hCU hT)
        (Relation.ReflTransGen.single ⟨p, hp⟩) hS, mul_zero]
  by_cases hall : ∀ T ∈ C, 0 < z T
  · obtain ⟨t, ht, hzt⟩ := IsRightPerronVectorOn.eq_smul hQ hC hy
      ⟨hall, fun T hT => by rw [hrad, one_mul]; exact hblock T hT⟩
    exact ⟨t, ht.le, hzt⟩
  · push Not at hall
    obtain ⟨T₀, hT₀, hz⟩ := hall
    have hz0' : z T₀ = 0 := le_antisymm hz (hz0 T₀ (hCU hT₀))
    refine ⟨0, le_rfl, fun T hT => ?_⟩
    rw [zero_mul]
    rw [← CensusShape.component_eq_of_mem_cycComponents hC hT₀] at hT
    exact eq_zero_of_reflTransGen_refs_of_mulVec_eq (fun T _ p => hQ T p) hU hz0 hzM (hCU hT₀)
      hz0' (CensusShape.reflTransGen_of_mem_comp' hT)

/-- **A vector invariant on a subcritical component vanishes there.** Let `Q` be strictly positive
and `w_T = Σ_S M_Q(T, S)·w_S`, the sum over the component of a rule, at every `T` of that
component, whose block radius is below one if the component is not acyclic. Then `w` vanishes on
the component. -/
private theorem eq_zero_on_component_of_componentRadius_lt_one {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {T : V} {w : V → ℝ}
    (heq : ∀ T' ∈ Condensation.component G T,
      w T' = ∑ S ∈ Condensation.component G T, G.meanMatrix Q T' S * w S)
    (hrad : ¬ Condensation.IsAcyclicComponent G T →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1) :
    ∀ T' ∈ Condensation.component G T, w T' = 0 := by
  intro T' hT'
  set M := G.meanMatrix Q with hMdef
  have hM0 : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun T p => (hQ T p).le
  by_cases hac : Condensation.IsAcyclicComponent G T
  · have hKT : Condensation.component G T = {T} := hac.1
    have hT'T : T' = T := by rw [hKT] at hT'; exact Finset.mem_singleton.1 hT'
    have hTT : M T T = 0 := by
      by_contra h
      obtain ⟨p, -, hp⟩ := (G.meanMatrix_pos_iff (fun T p => (hQ T p).le) T T).1
        (lt_of_le_of_ne (hM0 T T) (Ne.symm h))
      exact hac.2 ⟨p, hp⟩
    have := heq T (by rw [hKT]; exact Finset.mem_singleton_self T)
    rw [hKT, Finset.sum_singleton, hTT, zero_mul] at this
    rw [hT'T]; exact this
  · have hKc : Condensation.component G T ∈ Condensation.cycComponents G :=
      (Condensation.mem_cycComponents G _).2 ⟨T, hac, rfl⟩
    obtain ⟨g, hg0, hg⟩ := (componentRadius_lt_one_iff_exists_gap hQ hKc).1 (hrad hac)
    have hgpos : ∀ i ∈ Condensation.component G T, 0 < g i := fun i hi => by
      have := hg i hi
      have hs : 0 ≤ ∑ S ∈ Condensation.component G T, M i S * g S :=
        Finset.sum_nonneg fun S hS => mul_nonneg (hM0 i S) (hg0 S hS)
      linarith
    have hbound := Matrix.abs_le_div_mul_of_supersolution hM0 hgpos one_pos
      (fun i hi => by have := hg i hi; linarith) (e := w) (r := fun _ => 0)
      (fun i hi => by rw [add_zero]; exact heq i hi) (B := 0) (fun i _ => by simp) T' hT'
    rw [zero_div, zero_mul] at hbound
    exact abs_nonpos_iff.1 hbound

/-- **The nonnegative invariant vectors below a rule are the nonnegative combinations of the wall
directions.** Let `Q` be strictly positive with `ρ(M_Q) ≤ 1`, `R` a rule, `𝒞` exactly the critical
components maximal for `R`, and `y C` a wall direction for each `C ∈ 𝒞`. Every `z` nonnegative and
fixed by `M_Q` at every rule reachable from `R` is `Σ_{C ∈ 𝒞} c_C·y C` at those rules, for some
`c ≥ 0`. -/
theorem exists_eq_sum_wallDirection_of_mulVec_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {z : V → ℝ} (hz0 : ∀ T ∈ Condensation.downClosure G R, 0 ≤ z T)
    (hzM : ∀ T ∈ Condensation.downClosure G R, z T = (G.meanMatrix Q *ᵥ z) T) :
    ∃ c : Finset V → ℝ, (∀ C ∈ 𝒞, 0 ≤ c C) ∧
      ∀ T ∈ Condensation.downClosure G R, z T = ∑ C ∈ 𝒞, c C * y C T := by
  classical
  set M := G.meanMatrix Q
  set U := Condensation.downClosure G R with hUdef
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  have hMrefs : ∀ i j, M i j ≠ 0 → Condensation.Refs G i j := fun _ _ =>
    refs_of_meanMatrix_ne_zero
  have hUiff : ∀ T, T ∈ U ↔ Relation.ReflTransGen (Condensation.Refs G) R T := fun T =>
    mem_downClosure_iff_reflTransGen
  have hUstep : ∀ T ∈ U, ∀ S, Condensation.Refs G T S → S ∈ U := fun T hT S hTS =>
    (hUiff S).2 (((hUiff T).1 hT).tail hTS)
  have hmv : ∀ (x : V → ℝ) T, (M *ᵥ x) T = ∑ S, M T S * x S := fun x T => rfl
  -- each maximal critical component lies below `R`
  have hCU : ∀ C ∈ 𝒞, ∀ T ∈ C, T ∈ U := fun C hC T hT => by
    obtain ⟨hCc, -, S₀, hS₀, hRS₀⟩ := h1 C hC
    have hcomp := CensusShape.component_eq_of_mem_cycComponents hCc hS₀
    rw [← hcomp] at hT
    exact (hUiff T).2 (hRS₀.trans (CensusShape.reflTransGen_of_mem_comp' hT))
  -- below a maximal critical component the vector vanishes
  have hbelow : ∀ C ∈ 𝒞, ∀ T ∈ C, ∀ S, Relation.ReflTransGen (Condensation.Refs G) T S →
      S ∉ C → z S = 0 := fun C hC T hT S hTS hS =>
    eq_zero_of_reach_critical_of_mulVec_eq hQ hUstep hz0 hzM (h1 C hC).1 (h1 C hC).2.1 hT
      (hCU C hC T hT) hTS hS
  -- on a maximal critical component the vector is a multiple of the wall direction
  have hmult : ∀ C ∈ 𝒞, ∃ t : ℝ, 0 ≤ t ∧ ∀ T ∈ C, z T = t * y C T := fun C hC =>
    exists_eq_mul_on_critical_component_of_mulVec_eq hQ hUstep hz0 hzM (h1 C hC).1 (h1 C hC).2.1
      (hCU C hC) (hy C hC).1
  choose! c hc0 hcz using hmult
  refine ⟨c, hc0, ?_⟩
  -- the difference vanishes, by induction up the condensation
  set w : V → ℝ := fun T => z T - ∑ C ∈ 𝒞, c C * y C T with hwdef
  have hwM : ∀ T ∈ U, w T = (M *ᵥ w) T := fun T hT => by
    have hyM : ∀ C ∈ 𝒞, y C T = (M *ᵥ y C) T := fun C hC =>
      wallDirection_eq_meanMatrix_mulVec (h1 C hC).1 (h1 C hC).2.1 (hy C hC) ((hUiff T).1 hT)
    simp only [hwdef, hmv, mul_sub, Finset.sum_sub_distrib]
    rw [← hmv, ← hzM T hT]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [hyM C hC, hmv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  -- a rule reached from a member of `C` that reaches `C'` is in `C` (and `C' = C`)
  have hnotreach : ∀ C ∈ 𝒞, ∀ T₀ ∈ C, ∀ T, Relation.ReflTransGen (Condensation.Refs G) T₀ T →
      T ∉ C → ∀ C' ∈ 𝒞, ¬ ∃ S ∈ C', Relation.ReflTransGen (Condensation.Refs G) T S := by
    rintro C hC T₀ hT₀ T hT₀T hTC C' hC' ⟨S, hS, hTS⟩
    by_cases hCC : C = C'
    · subst hCC
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hT₀T with h | h
      · exact hTC (h ▸ hT₀)
      · exact hTC (mem_of_reach_of_reflTransGen_mem (h1 C hC).1 hT₀ h hTS hS)
    · exact h2 C hC C' hC' hCC ⟨T₀, hT₀, S, hS, hT₀T.trans hTS⟩
  have hwC : ∀ C ∈ 𝒞, ∀ T ∈ C, w T = 0 := fun C hC T hT => by
    have hrest : ∀ C' ∈ 𝒞, C' ≠ C → y C' T = 0 := fun C' hC' hne =>
      (hy C' hC').2.1 T ((hUiff T).1 (hCU C hC T hT)) fun ⟨S, hS, hTS⟩ =>
        h2 C hC C' hC' hne.symm ⟨T, hT, S, hS, hTS⟩
    simp only [hwdef]
    rw [Finset.sum_eq_single C (fun C' hC' hne => by rw [hrest C' hC' hne, mul_zero])
      (fun h => absurd hC h), hcz C hC T hT, sub_self]
  have hwbelow : ∀ C ∈ 𝒞, ∀ T₀ ∈ C, ∀ T, Relation.ReflTransGen (Condensation.Refs G) T₀ T →
      T ∉ C → w T = 0 := fun C hC T₀ hT₀ T hT₀T hTC => by
    have hTU : T ∈ U := (hUiff T).2 (((hUiff T₀).1 (hCU C hC T₀ hT₀)).trans hT₀T)
    simp only [hwdef]
    rw [hbelow C hC T₀ hT₀ T hT₀T hTC, Finset.sum_eq_zero fun C' hC' => by
      rw [(hy C' hC').2.1 T ((hUiff T).1 hTU) (hnotreach C hC T₀ hT₀ T hT₀T hTC C' hC'),
        mul_zero], sub_zero]
  have hmain : ∀ T, (∀ T' ∈ Condensation.component G T, T' ∈ U → w T' = 0) := by
    intro T
    induction T using Condensation.strictlyBelow_induction G with
    | h T ih =>
    intro T' hT' hT'U
    -- case: `T'` lies in a maximal critical component, or below one
    by_cases hin : ∃ C ∈ 𝒞, T' ∈ C
    · obtain ⟨C, hC, hT'C⟩ := hin
      exact hwC C hC T' hT'C
    push Not at hin
    by_cases hbel : ∃ C ∈ 𝒞, ∃ S ∈ C, Condensation.ReachByStep G S T'
    · obtain ⟨C, hC, S, hS, hST⟩ := hbel
      exact hwbelow C hC S hS T' hST.to_reflTransGen (hin C hC)
    push Not at hbel
    -- otherwise the component of `T'` is subcritical
    have hK : Condensation.component G T' = Condensation.component G T :=
      Condensation.component_eq_of_mem G hT'
    have hKU : ∀ T'' ∈ Condensation.component G T, T'' ∈ U := fun T'' hT'' => by
      rw [← hK] at hT''
      exact (hUiff T'').2 (((hUiff T').1 hT'U).trans (CensusShape.reflTransGen_of_mem_comp' hT''))
    -- the equation on the component, the outside being zero by induction
    have heq : ∀ T'' ∈ Condensation.component G T,
        w T'' = ∑ S ∈ Condensation.component G T, M T'' S * w S := fun T'' hT'' => by
      rw [hwM T'' (hKU T'' hT''), hmv,
        ← Finset.sum_subset (Finset.subset_univ (Condensation.component G T))]
      intro S _ hS
      by_cases h : M T'' S = 0
      · rw [h, zero_mul]
      · have hsb : Condensation.StrictlyBelow G S T :=
          Condensation.strictlyBelow_of_mult_ne_zero G hT''
            (p := (hMrefs T'' S h).choose) (hMrefs T'' S h).choose_spec hS
        rw [ih S hsb S (Condensation.mem_component_self G S)
          (hUstep T'' (hKU T'' hT'') S (hMrefs T'' S h)), mul_zero]
    refine eq_zero_on_component_of_componentRadius_lt_one hQ heq (fun _ => ?_) T' hT'
    rw [← hK]
    exact h3 T' hT'U fun C hC => ⟨hin C hC, fun ⟨S, hS, hST⟩ => hbel C hC S hS hST⟩
  intro T hT
  have := hmain T T (Condensation.mem_component_self G T) hT
  simp only [hwdef] at this
  linarith

/-- **The cone of nonnegative invariant vectors below a rule, both inclusions.** Let `Q` be strictly
positive with `ρ(M_Q) ≤ 1`, `R` a rule, `𝒞` exactly the critical components maximal for `R`, and
`y C` a wall direction for each `C ∈ 𝒞`. A vector `z` is nonnegative and fixed by `M_Q` at every
rule reachable from `R` iff it equals `Σ_{C ∈ 𝒞} c_C·y C` at those rules for some `c ≥ 0`. -/
theorem nonneg_and_mulVec_eq_iff_exists_eq_sum_wallDirection {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V}
    {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    (z : V → ℝ) :
    ((∀ T ∈ Condensation.downClosure G R, 0 ≤ z T) ∧
      ∀ T ∈ Condensation.downClosure G R, z T = (G.meanMatrix Q *ᵥ z) T) ↔
    ∃ c : Finset V → ℝ, (∀ C ∈ 𝒞, 0 ≤ c C) ∧
      ∀ T ∈ Condensation.downClosure G R, z T = ∑ C ∈ 𝒞, c C * y C T := by
  classical
  refine ⟨fun h => exists_eq_sum_wallDirection_of_mulVec_eq hQ hcrit h𝒞 hy h.1 h.2, ?_⟩
  rintro ⟨c, hc0, hcz⟩
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  have hsubU : ∀ C ∈ 𝒞, ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 :=
    fun C hC T hTD hTC ⟨S₁, hS₁C, hTS₁⟩ => h3 T hTD fun C' hC' => ⟨fun hTC' => by
      by_cases hCC : C' = C
      · exact hTC (hCC ▸ hTC')
      · exact h2 C' hC' C hC hCC ⟨T, hTC', S₁, hS₁C, hTS₁⟩, fun ⟨S', hS', hST⟩ => by
      by_cases hCC : C' = C
      · subst hCC
        exact hTC (mem_of_reach_of_reflTransGen_mem (h1 C' hC').1 hS' hST hTS₁ hS₁C)
      · exact h2 C' hC' C hC hCC ⟨S', hS', S₁, hS₁C, hST.to_reflTransGen.trans hTS₁⟩⟩
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · rw [hcz T hT]
    exact Finset.sum_nonneg fun C hC => mul_nonneg (hc0 C hC)
      ((wallDirection_nonneg_and_pos (h1 C hC).1 (fun T _ p => hQ T p) (hsubU C hC)
        (hy C hC)).1 T hT)
  · have hMz : (G.meanMatrix Q *ᵥ z) T =
        (G.meanMatrix Q *ᵥ fun S => ∑ C ∈ 𝒞, c C * y C S) T := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hM : G.meanMatrix Q T S = 0
      · rw [hM, zero_mul, zero_mul]
      · have hS : S ∈ Condensation.downClosure G R := mem_downClosure_iff_reflTransGen.2
          ((mem_downClosure_iff_reflTransGen.1 hT).tail
            (refs_of_meanMatrix_ne_zero hM))
        rw [hcz S hS]
    rw [hMz, hcz T hT]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [wallDirection_eq_meanMatrix_mulVec (h1 C hC).1 (h1 C hC).2.1 (hy C hC)
      (mem_downClosure_iff_reflTransGen.1 hT), Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring

/-- **Every nonnegative invariant direction gives a limit point.** Let `G` be productive, `γ` a
positive charge, `Q` proper and strictly positive with `ρ(M_Q) ≤ 1`, `R` a rule and `𝒞` the nonempty
family of the critical components maximal for `R`, with a wall direction `y C` for each, a right
Perron vector on `C` extended by `M_Q` to the rules reachable from `R`. For every `z` nonnegative
and fixed by `M_Q` at every rule reachable from `R`, with `z(R) > 0`, the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·z(S))/z(R)` is the limit of the read-off share vectors at `R` along some
sequence of proper subcritical laws converging to `Q`. Here `n_R` is the number of productions of
`R` and `c_p(S)` counts the references of `p` to `S`. -/
theorem exists_tendsto_chartInv_of_mulVec_eq (hprod : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V}
    {𝒞 : Finset (Finset V)} (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {z : V → ℝ} (hz0 : ∀ T ∈ Condensation.downClosure G R, 0 ≤ z T)
    (hzM : ∀ T ∈ Condensation.downClosure G R, z T = (G.meanMatrix Q *ᵥ z) T) (hzR : 0 < z R) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsSubcriticalLaw (P n)) ∧
      Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n (p : G.Production R) => G.chartInv γ (P n) R p) atTop
        (𝓝 fun p => G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * z S) / z R) := by
  classical
  obtain ⟨c, hc0, hcz⟩ := exists_eq_sum_wallDirection_of_mulVec_eq hQ hcrit h𝒞 hy hz0 hzM
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  have hRD : R ∈ Condensation.downClosure G R :=
    mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl
  -- each wall direction is positive at `R`
  have hsubU : ∀ C ∈ 𝒞, ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 :=
    fun C hC T hTD hTC ⟨S₁, hS₁C, hTS₁⟩ => h3 T hTD fun C' hC' => ⟨fun hTC' => by
      by_cases hCC : C' = C
      · exact hTC (hCC ▸ hTC')
      · exact h2 C' hC' C hC hCC ⟨T, hTC', S₁, hS₁C, hTS₁⟩, fun ⟨S', hS', hST⟩ => by
      by_cases hCC : C' = C
      · subst hCC
        exact hTC (mem_of_reach_of_reflTransGen_mem (h1 C' hC').1 hS' hST hTS₁ hS₁C)
      · exact h2 C' hC' C hC hCC ⟨S', hS', S₁, hS₁C, hST.to_reflTransGen.trans hTS₁⟩⟩
  have hyR : ∀ C ∈ 𝒞, 0 < y C R := fun C hC => by
    obtain ⟨-, -, S₀, hS₀C, hRS₀⟩ := h1 C hC
    exact (wallDirection_nonneg_and_pos (h1 C hC).1 (fun T _ p => hQ T p) (hsubU C hC)
      (hy C hC)).2 R hRD ⟨S₀, hS₀C, hRS₀⟩
  refine exists_tendsto_chartInv_of_mem_convexHull hprod hγ hQp hQ hcrit h𝒞ne h𝒞 hy ?_
  set W : Finset V → G.Production R → ℝ := fun C p => G.n R * Q R p *
    (∑ S, (G.mult R p S : ℝ) * y C S) / y C R with hWdef
  have hcomb : (fun p => G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * z S) / z R) =
      ∑ C ∈ 𝒞, (c C * y C R / z R) • W C := by
    funext p
    rw [Finset.sum_apply]
    simp only [hWdef, Pi.smul_apply, smul_eq_mul]
    have hzS : ∀ S, (G.mult R p S : ℝ) * z S =
        ∑ C ∈ 𝒞, c C * ((G.mult R p S : ℝ) * y C S) := fun S => by
      by_cases hm : G.mult R p S = 0
      · simp [hm]
      · have hS : S ∈ Condensation.downClosure G R :=
          mem_downClosure_iff_reflTransGen.2 (Relation.ReflTransGen.single ⟨p, hm⟩)
        rw [hcz S hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ => by ring
    simp_rw [hzS]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Finset.mul_sum]
    field_simp [(hyR C hC).ne', hzR.ne']
  rw [hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun C hC => div_nonneg
    (mul_nonneg (hc0 C hC) (hyR C hC).le) hzR.le) ?_
    (fun C hC => subset_convexHull ℝ _ ⟨C, hC, rfl⟩)
  rw [← Finset.sum_div, ← hcz R hRD, div_self hzR.ne']

end Skeleton

end PricedGrammars
