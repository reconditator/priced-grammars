/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.NonnegMatrix.StrictSubinvariance
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.WallDirections

/-!
# Safe approaches to the points of the hull at several maximal critical components

On a productive finite skeleton, at a positive charge, let `Q` be proper and
strictly positive with `ρ(M_Q) ≤ 1`, and `R` a rule with a nonempty family `𝒞` of maximal critical
components. `PricedGrammars/Pricing/ReducibleWallHull.lean` locates every limit point of the
read-offs at `R` along safe approaches of `Q` in the convex hull of the vertex rows. This module
proves the converse: every point of that hull is the limit of the read-offs along some sequence of
proper subcritical laws converging to `Q`. The approaching laws are chosen so that the fraction of
the expected charge carried by each maximal component converges to any prescribed coefficient.

## Main results

* `Skeleton.exists_tendsto_chartInv_of_mem_convexHull` — productive, positive charge,
  `Q` proper, strictly positive, `ρ(M_Q) ≤ 1`, `𝒞` exactly the maximal critical components for
  `R` with wall directions `y C`: every point of the hull of the vertex rows is a limit of the
  read-offs at `R` along proper subcritical laws `P_n → Q`.
* `Skeleton.exists_safe_approach_tendsto_blockFraction` — for mutually unreachable critical
  components and any coefficients `μ ≥ 0` summing to one, proper subcritical laws `P_n → Q`
  whose block fractions tend to `μ`.
* `Skeleton.componentRadius_lt_one_of_lower_rows` — lowering by a factor `1 − s`, `0 < s < 1`,
  the rows of a critical block at a nonempty set of its rules makes the block subcritical.
* `Skeleton.continuousAt_expectedCharge` — the expected charge is continuous in the rows at
  every subcritical table.
* `Skeleton.exists_production_mult_eq_zero_of_isProductive` — on a skeleton, a set
  holding a productive rule has a rule with a production that references none of the set.

## Modeling decisions

* The approaching laws are laws that are read, for an existence statement: away from the critical
  components they are `Q`; at a rule of a critical component `K` that has a production
  referencing no rule of `K`, the law takes such a production with an extra probability `s_K` and
  follows `Q`'s row with the remaining `1 − s_K`. Nothing here is priced, installed, or offered as
  an operation on a grammar.
* The coefficients are met exactly at every stage: each maximal component's parameter is chosen
  by the intermediate value theorem, using that the expected charge on the component diverges as its
  parameter tends to zero (`Skeleton.tendsto_expectedCharge_div_of_critical_block`) and does
  not depend on the parameters of the other maximal components.

## Scope

* Finite skeletons; `Q` strictly positive at every rule; the skeleton productive. Only existence
  of an approach is claimed for each point; no particular approach (such as the size tilt) is
  located on the hull.
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A set holding a productive rule has a rule with a production referencing none of it.** On
a skeleton, if `T ∈ C` is productive, some rule `T' ∈ C` has a production that
references no rule of `C` (the deepest node of `C` in a finite derivation). -/
theorem exists_production_mult_eq_zero_of_isProductive {C : Finset V}
    {T : V} (hprod : G.IsProductive T) (hT : T ∈ C) :
    ∃ T' ∈ C, ∃ e : G.Production T', ∀ S ∈ C, G.mult T' e S = 0 := by
  induction hprod with
  | @step T p _ ih =>
    by_cases hall : ∀ S ∈ C, G.mult T p S = 0
    · exact ⟨T, hT, p, hall⟩
    · push Not at hall
      obtain ⟨S, hSC, hS⟩ := hall
      exact ih S hS hSC

/-- **Lowering the rows of a critical block at its exits makes it subcritical.** Let `Q` be
strictly positive, `C` a cyclic component with `ρ(M_Q|_C) = 1`, `0 < s < 1`, and `X ⊆ C` nonempty.
If nonnegative rows `P` have `M_P(T, S) = (1 − s)·M_Q(T, S)` for `T ∈ X`, `S ∈ C`, and
`M_P(T, S) = M_Q(T, S)` for `T ∈ C \ X`, `S ∈ C`, then `ρ(M_P|_C) < 1`. -/
theorem componentRadius_lt_one_of_lower_rows {Q P : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hP : ∀ T (p : G.Production T), 0 ≤ P T p) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hrad : (G.meanMatrix Q).componentRadius C = 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {X : Finset V} (hXC : X ⊆ C) (hX : X.Nonempty)
    (hrowX : ∀ T ∈ X, ∀ S ∈ C, G.meanMatrix P T S = (1 - s) * G.meanMatrix Q T S)
    (hrow : ∀ T ∈ C, T ∉ X → ∀ S ∈ C, G.meanMatrix P T S = G.meanMatrix Q T S) :
    (G.meanMatrix P).componentRadius C < 1 := by
  classical
  obtain ⟨T₀, hT₀X⟩ := hX
  have hT₀C := hXC hT₀X
  have : Nonempty V := ⟨T₀⟩
  set v := G.rightPerronVector Q C with hvdef
  have hv := isRightPerronVectorOn_rightPerronVector hQ hC
  rw [← hvdef] at hv
  have hv2 : ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * v S = v R := fun R hR => by
    rw [hv.2 R hR, hrad, one_mul]
  set A := (G.meanMatrix P).blockOn (C : Set V) with hAdef
  have hMP : ∀ i j, 0 ≤ G.meanMatrix P i j := G.meanMatrix_nonneg hP
  have hAnn : ∀ i j, 0 ≤ A i j := Matrix.blockOn_nonneg hMP _
  have hMQpos : ∀ T S, Condensation.Refs G T S → 0 < G.meanMatrix Q T S := fun T _ =>
    meanMatrix_pos_of_refs_of_forall_pos (hQ T)
  have hApos : ∀ T ∈ C, ∀ S ∈ C, Condensation.Refs G T S → 0 < A T S := fun T hT S hS h => by
    rw [hAdef, Matrix.blockOn_of_mem (Finset.mem_coe.2 hT) (Finset.mem_coe.2 hS)]
    by_cases hTX : T ∈ X
    · rw [hrowX T hTX S hS]
      exact mul_pos (by linarith) (hMQpos T S h)
    · rw [hrow T hT hTX S hS]
      exact hMQpos T S h
  -- every rule of `C` reaches `T₀` along positive entries of the block
  have hreach : ∀ i ∈ C, Matrix.Reachable A i T₀ := by
    intro i hi
    have hiT := PoweredComponent.reach_of_mem_cycComponents hC hi hT₀C
    induction hiT using Relation.TransGen.head_induction_on with
    | single h => exact Matrix.reachable_of_apply_pos (hApos _ hi _ hT₀C h)
    | @head i i' h h' ih =>
      have hi' : i' ∈ C := mem_of_reach_of_reflTransGen_mem hC hi (Relation.TransGen.single h)
        h'.to_reflTransGen hT₀C
      exact (Matrix.reachable_of_apply_pos (hApos i hi i' hi' h)).trans hAnn (ih hi')
  set z : V → ℝ := fun i => if i ∈ C then v i else 0 with hzdef
  set w : V → ℝ := fun i => if i ∈ X then s * v i else 0 with hwdef
  have hσ : 0 < ∑ S ∈ C, v S := Finset.sum_pos (fun S hS => hv.1 S hS) ⟨T₀, hT₀C⟩
  have hρ := Matrix.spectralRadius_lt_one_of_gap (A := A) (z := z) (w := w) (T := C) (R₀ := T₀)
    (θ := s * v T₀ / ∑ S ∈ C, v S) hAnn
    (fun i j hi => Matrix.blockOn_of_notMem_left (Finset.mem_coe.not.2 hi))
    (fun i j hj => Matrix.blockOn_of_notMem_right (Finset.mem_coe.not.2 hj)) hT₀C
    (fun i hi => (hreach i hi).elim fun k hk => ⟨k, hk.2⟩)
    (fun i hi => by simp only [hzdef, if_pos hi]; exact hv.1 i hi)
    (fun i hi => by simp only [hzdef, if_neg hi])
    (fun i => by
      simp only [hwdef]
      split_ifs with h
      · exact mul_nonneg hs0.le (hv.1 i (hXC h)).le
      · exact le_rfl)
    (div_pos (mul_pos hs0 (hv.1 T₀ hT₀C)) hσ)
    (fun i hi => by
      simp only [hzdef, hwdef, if_pos hi, if_pos hT₀X]
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun S hS => (hv.1 S hS).le) hi)
        (mul_pos hs0 (hv.1 T₀ hT₀C)).le)
    (fun i hi => by
      rw [hAdef, Matrix.blockOn_mulVec_apply_of_mem _ _ _ hi]
      have hzC : ∀ S ∈ C, z S = v S := fun S hS => by simp only [hzdef, if_pos hS]
      rw [Finset.sum_congr rfl fun S hS => by rw [hzC S hS], hzC i hi]
      by_cases hiX : i ∈ X
      · simp only [hwdef, if_pos hiX]
        rw [Finset.sum_congr rfl fun S hS => by rw [hrowX i hiX S hS, mul_assoc],
          ← Finset.mul_sum, hv2 i hi]
        exact le_of_eq (by ring)
      · simp only [hwdef, if_neg hiX, add_zero]
        rw [Finset.sum_congr rfl fun S hS => by rw [hrow i hi hiX S hS], hv2 i hi])
  rw [Matrix.componentRadius_eq, Matrix.realRadius_lt_one_iff]
  exact hρ

/-- **The expected charge is continuous at a subcritical table**: as rows converge to a table of
spectral radius below one, the expected charges converge. -/
theorem continuousAt_expectedCharge (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : G.IsSubcriticalLaw Q) :
    ContinuousAt (fun P : G.ProdFun => G.expectedCharge γ P) Q := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact continuousAt_of_tendsto_nhds (y := fun x => isEmptyElim x) (by
      rw [show (fun P : G.ProdFun => G.expectedCharge γ P) = fun _ => fun x => isEmptyElim x
        from funext fun _ => funext fun x => isEmptyElim x]
      exact tendsto_const_nhds)
  have hM : Continuous fun P : G.ProdFun => G.meanMatrix P := continuous_meanMatrix
  have hd : Continuous fun P : G.ProdFun => G.chargePerNode γ P := by
    refine continuous_pi fun T => ?_
    simp only [chargePerNode_apply]
    exact continuous_finsetSum _ fun q _ => by fun_prop
  have hopen : IsOpen {P : G.ProdFun | G.IsSubcriticalLaw P} :=
    (Matrix.isOpen_setOf_spectralRadius_lt (V := V) 1).preimage
      ((continuous_id.matrix_map Complex.continuous_ofReal).comp hM)
  have hsum : ∀ P : G.ProdFun, G.IsSubcriticalLaw P →
      ∀ i j, Summable fun k => (G.meanMatrix P ^ k) i j := fun P hP =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hP
  have heq : ∀ᶠ P in 𝓝 Q, G.expectedCharge γ P =
      (1 - G.meanMatrix P)⁻¹ *ᵥ G.chargePerNode γ P := by
    filter_upwards [hopen.mem_nhds hQ] with P hP
    exact (Matrix.inv_one_sub_mulVec_eq_neumannSolve (hsum P hP) _).symm
  have hinv := Matrix.tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_summable_pow_entry
    (hsum Q hQ)) (hM.tendsto Q)
  have hlim : Tendsto (fun P : G.ProdFun => (1 - G.meanMatrix P)⁻¹ *ᵥ G.chargePerNode γ P) (𝓝 Q)
      (𝓝 ((1 - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode γ Q)) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
      (hinv.prodMk_nhds (hd.tendsto Q))
  rw [ContinuousAt, heq.self_of_nhds]
  exact hlim.congr' (heq.mono fun P h => h.symm)

/-- **A family of laws raising the exit productions of the critical components.** On a productive
skeleton let `Q` be proper and strictly positive with `ρ(M_Q) ≤ 1`. There is a continuous family
`L` of tables, indexed by one parameter `σ K` for each set `K` of rules, such that: `L σ` is proper
and subcritical when `σ K ∈ (0, 1)` at every cyclic component `K` of block radius one; the row of
`L σ` at a rule depends on `σ` only through the parameter of the rule's component; and it is the
row of `Q` when that parameter is zero. -/
private theorem exists_exitRaised_family (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) :
    ∃ L : (Finset V → ℝ) → G.ProdFun, Continuous L ∧
      (∀ σ : Finset V → ℝ, (∀ K ∈ Condensation.cycComponents G,
        (G.meanMatrix Q).componentRadius K = 1 → 0 < σ K ∧ σ K < 1) →
          G.IsProperLaw (L σ) ∧ G.IsSubcriticalLaw (L σ)) ∧
      (∀ (σ σ' : Finset V → ℝ) (T : V),
        σ (Condensation.component G T) = σ' (Condensation.component G T) → L σ T = L σ' T) ∧
      ∀ (σ : Finset V → ℝ) (T : V), σ (Condensation.component G T) = 0 → L σ T = Q T := by
  classical
  -- the critical components, the exit-capable rules and their exits
  set 𝒦 := (Condensation.cycComponents G).filter
    (fun K => (G.meanMatrix Q).componentRadius K = 1) with h𝒦def
  have hmem𝒦 : ∀ K, K ∈ 𝒦 ↔ K ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius K = 1 := fun K => by rw [h𝒦def, Finset.mem_filter]
  set Xc : V → Prop := fun T => ∃ e : G.Production T,
    ∀ S ∈ Condensation.component G T, G.mult T e S = 0 with hXcdef
  set pe : ∀ T, G.Production T → ℝ := fun T q =>
    if h : Xc T then (if q = h.choose then 1 else 0) else 0 with hpedef
  set θ : (Finset V → ℝ) → V → ℝ := fun σ T =>
    if Condensation.component G T ∈ 𝒦 ∧ Xc T then σ (Condensation.component G T) else 0
    with hθdef
  set L : (Finset V → ℝ) → G.ProdFun := fun σ T q =>
    (1 - θ σ T) * Q T q + θ σ T * pe T q with hLdef
  have hpe0 : ∀ T q, 0 ≤ pe T q := fun T q => by
    simp only [hpedef]
    split_ifs <;> norm_num
  have hpe1 : ∀ T, Xc T → ∑ q, pe T q = 1 := fun T h => by
    simp only [hpedef, dif_pos h]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hpemult : ∀ T S, S ∈ Condensation.component G T →
      ∑ q, pe T q * (G.mult T q S : ℝ) = 0 := fun T S hS => by
    by_cases h : Xc T
    · simp only [hpedef, dif_pos h, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), h.choose_spec S hS,
        Nat.cast_zero]
    · simp only [hpedef, dif_neg h, zero_mul, Finset.sum_const_zero]
  have hθ : ∀ σ T, θ σ T = 0 ∨ (Xc T ∧ Condensation.component G T ∈ 𝒦 ∧
      θ σ T = σ (Condensation.component G T)) := fun σ T => by
    simp only [hθdef]
    split_ifs with h
    · exact Or.inr ⟨h.2, h.1, rfl⟩
    · exact Or.inl rfl
  have hθrange : ∀ σ, (∀ K ∈ 𝒦, 0 ≤ σ K ∧ σ K ≤ 1) → ∀ T, 0 ≤ θ σ T ∧ θ σ T ≤ 1 :=
    fun σ hσ T => by
      rcases hθ σ T with h | ⟨-, hK, h⟩
      · rw [h]; exact ⟨le_rfl, zero_le_one⟩
      · rw [h]; exact hσ _ hK
  -- the laws are proper
  have hLproper : ∀ σ, (∀ K ∈ 𝒦, 0 ≤ σ K ∧ σ K ≤ 1) → G.IsProperLaw (L σ) := fun σ hσ => by
    refine ⟨fun T q => ?_, fun T => ?_⟩
    · obtain ⟨h0, h1⟩ := hθrange σ hσ T
      exact add_nonneg (mul_nonneg (by linarith) (hQ T q).le) (mul_nonneg h0 (hpe0 T q))
    · simp only [hLdef]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQp.2 T]
      rcases hθ σ T with h | ⟨hX, -, -⟩
      · rw [h]; ring
      · rw [hpe1 T hX]; ring
  have hLnn : ∀ σ, (∀ K ∈ 𝒦, 0 ≤ σ K ∧ σ K ≤ 1) → ∀ T q, 0 ≤ L σ T q := fun σ hσ =>
    (hLproper σ hσ).1
  -- the mean matrix of the laws
  have hML : ∀ σ T S, G.meanMatrix (L σ) T S = (1 - θ σ T) * G.meanMatrix Q T S +
      θ σ T * ∑ q, pe T q * (G.mult T q S : ℝ) := fun σ T S => by
    simp only [meanMatrix_apply, hLdef, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hMLcomp : ∀ σ T S, S ∈ Condensation.component G T →
      G.meanMatrix (L σ) T S = (1 - θ σ T) * G.meanMatrix Q T S := fun σ T S hS => by
    rw [hML, hpemult T S hS, mul_zero, add_zero]
  -- the laws are subcritical when every critical component's parameter lies in `(0, 1)`
  have hLsub : ∀ σ, (∀ K ∈ 𝒦, 0 < σ K ∧ σ K < 1) → G.IsSubcriticalLaw (L σ) := fun σ hσ => by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact isSubcriticalLaw_of_isEmpty G _
    have hσ' : ∀ K ∈ 𝒦, 0 ≤ σ K ∧ σ K ≤ 1 := fun K hK => ⟨(hσ K hK).1.le, (hσ K hK).2.le⟩
    refine G.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component (hLnn σ hσ')
      fun x => ?_
    set K := Condensation.component G x with hKdef
    have hcompK : ∀ T ∈ K, Condensation.component G T = K := fun T hT =>
      Condensation.component_eq_of_mem G hT
    rw [← Matrix.realRadius_lt_one_iff, ← Matrix.componentRadius_eq]
    by_cases hK : K ∈ 𝒦
    · obtain ⟨hKc, hKr⟩ := (hmem𝒦 K).1 hK
      obtain ⟨T₁, hT₁K⟩ := PoweredComponent.nonempty_of_mem_cycComponents hKc
      obtain ⟨T', hT'K, e, he⟩ := exists_production_mult_eq_zero_of_isProductive
        (hprod T₁) hT₁K
      have hXT : ∀ T ∈ K, Xc T → θ σ T = σ K := fun T hT hX => by
        simp only [hθdef]
        rw [if_pos ⟨by rw [hcompK T hT]; exact hK, hX⟩, hcompK T hT]
      refine componentRadius_lt_one_of_lower_rows hQ (hLnn σ hσ') hKc hKr (hσ K hK).1
        (hσ K hK).2 (X := K.filter Xc) (Finset.filter_subset _ _)
        ⟨T', Finset.mem_filter.2 ⟨hT'K, e, fun S hS => he S (by rwa [hcompK T' hT'K] at hS)⟩⟩
        (fun T hT S hS => ?_) (fun T hT hTX S hS => ?_)
      · obtain ⟨hTK, hX⟩ := Finset.mem_filter.1 hT
        rw [hMLcomp σ T S (by rwa [hcompK T hTK]), hXT T hTK hX]
      · have hX : ¬ Xc T := fun hX => hTX (Finset.mem_filter.2 ⟨hT, hX⟩)
        rw [hMLcomp σ T S (by rwa [hcompK T hT])]
        rcases hθ σ T with h | ⟨h, -, -⟩
        · rw [h, sub_zero, one_mul]
        · exact absurd h hX
    · have hrowK : ∀ T ∈ K, L σ T = Q T := fun T hT => by
        have h0 : θ σ T = 0 := by
          rcases hθ σ T with h | ⟨-, h, -⟩
          · exact h
          · rw [hcompK T hT] at h; exact absurd h hK
        funext q
        simp only [hLdef, h0, sub_zero, one_mul, zero_mul, add_zero]
      have hblk : (G.meanMatrix (L σ)).blockOn (K : Set V) =
          (G.meanMatrix Q).blockOn (K : Set V) := blockOn_meanMatrix_congr_of_eqOn hrowK
      rw [Matrix.componentRadius_eq, hblk, ← Matrix.componentRadius_eq]
      by_cases hac : Condensation.IsAcyclicComponent G x
      · rw [hKdef, componentRadius_component_eq_zero_of_isAcyclicComponent
          (fun T q => (hQ T q).le) hac]
        exact one_pos
      · have hKc : K ∈ Condensation.cycComponents G :=
          (Condensation.mem_cycComponents _ _).2 ⟨x, hac, rfl⟩
        refine lt_of_le_of_ne ((Matrix.componentRadius_le_realRadius
          (G.meanMatrix_nonneg fun T q => (hQ T q).le) K).trans hcrit) fun h1 => ?_
        exact hK ((hmem𝒦 K).2 ⟨hKc, h1⟩)
  have hθcont : ∀ T, Continuous fun σ => θ σ T := fun T => by
    simp only [hθdef]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hLcont : Continuous L := continuous_pi fun T => continuous_pi fun q =>
    ((continuous_const.sub (hθcont T)).mul continuous_const).add
      ((hθcont T).mul continuous_const)
  refine ⟨L, hLcont, fun σ hσ => ?_, fun σ σ' T h => ?_, fun σ T h => ?_⟩
  · have hσ' : ∀ K ∈ 𝒦, 0 < σ K ∧ σ K < 1 := fun K hK =>
      hσ K ((hmem𝒦 K).1 hK).1 ((hmem𝒦 K).1 hK).2
    exact ⟨hLproper σ fun K hK => ⟨(hσ' K hK).1.le, (hσ' K hK).2.le⟩, hLsub σ hσ'⟩
  · simp only [hLdef, hθdef, h]
  · funext q
    have h0 : θ σ T = 0 := by simp only [hθdef, h, ite_self]
    simp only [hLdef, h0, sub_zero, one_mul, zero_mul, add_zero]

/-- **Safe approaches with prescribed block fractions.** On a productive skeleton,
at a positive charge, let `Q` be proper and strictly positive with `ρ(M_Q) ≤ 1`, and `𝒞` a finite
family of critical cyclic components (block radius one), none reaching another. For every
coefficient vector `μ ≥ 0` on `𝒞` summing to one there are proper subcritical laws `P_n → Q`
along which the fraction of the total expected charge on `⋃ 𝒞` carried by each `C ∈ 𝒞` tends to
`μ C`. The laws are read (each critical component's exits are taken with a small extra
probability, at a rate chosen per component); nothing is priced or installed. -/
theorem exists_safe_approach_tendsto_blockFraction (hprod : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius C = 1)
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    {μ : Finset V → ℝ} (hμ0 : ∀ C ∈ 𝒞, 0 ≤ μ C) (hμ1 : ∑ C ∈ 𝒞, μ C = 1) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsSubcriticalLaw (P n)) ∧
      Tendsto P atTop (𝓝 Q) ∧
      ∀ C ∈ 𝒞, Tendsto (fun n => (∑ S ∈ C, G.expectedCharge γ (P n) S) /
        ∑ C' ∈ 𝒞, ∑ S ∈ C', G.expectedCharge γ (P n) S) atTop (𝓝 (μ C)) := by
  classical
  -- `𝒞` is nonempty, so the rule type is nonempty
  obtain ⟨C₀, hC₀⟩ : 𝒞.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hμ1
    exact zero_ne_one hμ1
  obtain ⟨T₀, -⟩ := PoweredComponent.nonempty_of_mem_cycComponents (h𝒞 C₀ hC₀).1
  have : Nonempty V := ⟨T₀⟩
  obtain ⟨L, hLc, hL, hLrow, hLzero⟩ := exists_exitRaised_family hprod hQp hQ hcrit
  -- locality: the expected charges on a member read only its parameter and those not in `𝒞`
  have hloc : ∀ C ∈ 𝒞, ∀ σ σ' : Finset V → ℝ, (∀ K, (K ∉ 𝒞 ∨ K = C) → σ K = σ' K) →
      ∀ S ∈ C, G.expectedCharge γ (L σ) S = G.expectedCharge γ (L σ') S := by
    intro C hC σ σ' hσσ' S hS
    refine G.expectedCharge_congr_of_eqOn_downClosure (R := S) (fun T hT q => ?_) S
      (mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl)
    refine congrFun (hLrow σ σ' T (hσσ' _ ?_)) q
    by_cases hK : Condensation.component G T ∈ 𝒞
    · right
      by_contra hne
      exact hdisj C hC _ hK (fun h => hne h.symm) ⟨S, hS, T,
        Condensation.mem_component_self G T, mem_downClosure_iff_reflTransGen.1 hT⟩
    · exact Or.inl hK
  -- the stage parameters
  set b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hbdef
  have hb0 : ∀ n, 0 < b n := fun n => by simp only [hbdef]; positivity
  have hb1 : ∀ n, b n < 1 := fun n => by
    simp only [hbdef]
    rw [div_lt_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set σ0 : ℕ → Finset V → ℝ := fun n K => if K ∈ 𝒞 then 1 / 2 else b n with hσ0def
  set f : ℕ → Finset V → ℝ → ℝ := fun n C s =>
    ∑ S ∈ C, G.expectedCharge γ (L (Function.update (σ0 n) C s)) S with hfdef
  have hrange : ∀ n C s, 0 < s → s < 1 →
      ∀ K, 0 < Function.update (σ0 n) C s K ∧ Function.update (σ0 n) C s K < 1 :=
    fun n C s hs0 hs1 K => by
      rw [Function.update_apply]
      split_ifs
      · exact ⟨hs0, hs1⟩
      · simp only [hσ0def]
        split_ifs
        · norm_num
        · exact ⟨hb0 n, hb1 n⟩
  have hLcont : ∀ n C, Continuous fun s => L (Function.update (σ0 n) C s) := fun n C =>
    hLc.comp (continuous_const.update C continuous_id)
  -- the block total on a member diverges as its parameter tends to zero
  have hblow : ∀ n, ∀ C ∈ 𝒞, Tendsto (f n C) (𝓝[>] 0) atTop := by
    intro n C hC
    refine (tendsto_expectedCharge_div_of_critical_block hγ (h𝒞 C hC).1
      (fun T _ q => hQ T q) (h𝒞 C hC).2 (P := fun s => L (Function.update (σ0 n) C s))
      (fun T hT q => ?_) ?_).1
    · have h0 : L (Function.update (σ0 n) C 0) T q = Q T q := by
        refine congrFun (hLzero _ T ?_) q
        rw [CensusShape.component_eq_of_mem_cycComponents (h𝒞 C hC).1 hT, Function.update_self]
      rw [← h0]
      exact (((continuous_apply q).comp (continuous_apply T)).comp (hLcont n C)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact hL _ fun K _ _ => hrange n C s hs.1 hs.2 K
  -- the block total is continuous in the parameter on `(0, 1)`
  have hfcont : ∀ n C, ContinuousOn (f n C) (Set.Ioo 0 1) := by
    intro n C s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h : ContinuousAt (fun s => G.expectedCharge γ (L (Function.update (σ0 n) C s))) s :=
      ContinuousAt.comp (g := fun P => G.expectedCharge γ P)
        (continuousAt_expectedCharge γ (hL _ fun K _ _ => hrange n C s hs.1 hs.2 K).2)
        (hLcont n C).continuousAt
    have hS : ∀ S, ContinuousAt
        (fun s => G.expectedCharge γ (L (Function.update (σ0 n) C s)) S) s := fun S =>
      (continuous_apply S).continuousAt.comp h
    exact tendsto_finsetSum C fun S _ => hS S
  -- the targets and the parameters that meet them
  set B : ℕ → ℝ := fun n => ∑ C ∈ 𝒞, |f n C (b n)| with hBdef
  have hB0 : ∀ n, 0 ≤ B n := fun n => Finset.sum_nonneg fun C _ => abs_nonneg _
  set Tn : ℕ → ℝ := fun n => ((n : ℝ) + 1) * (B n + n + 1) with hTndef
  have hTn0 : ∀ n, 0 < Tn n := fun n => by
    simp only [hTndef]
    have := hB0 n
    positivity
  set tgt : ℕ → Finset V → ℝ := fun n C => (μ C + 1 / ((n : ℝ) + 1)) * Tn n with htgtdef
  have hsC : ∀ n, ∀ C ∈ 𝒞, ∃ s, 0 < s ∧ s ≤ b n ∧ f n C s = tgt n C := by
    intro n C hC
    have hfb : f n C (b n) < tgt n C := by
      have h1 : f n C (b n) ≤ B n := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun C => |f n C (b n)|) (fun _ _ => abs_nonneg _) hC)
      have h2 : B n + n + 1 ≤ tgt n C := by
        simp only [htgtdef, hTndef]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [add_mul, show 1 / ((n : ℝ) + 1) * (((n : ℝ) + 1) * (B n + n + 1)) =
          B n + n + 1 by field_simp]
        have := mul_nonneg (hμ0 C hC) (hTn0 n).le
        simp only [hTndef] at this
        linarith
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    obtain ⟨s₀, hs₀f, hs₀⟩ := (((hblow n C hC).eventually_ge_atTop (tgt n C)).and
      (Ioo_mem_nhdsGT (hb0 n))).exists
    have hsub : Set.Icc s₀ (b n) ⊆ Set.Ioo 0 1 := fun s hs =>
      ⟨lt_of_lt_of_le hs₀.1 hs.1, lt_of_le_of_lt hs.2 (hb1 n)⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hs₀.2.le ((hfcont n C).mono hsub)
      ⟨hfb.le, hs₀f⟩
    exact ⟨s, lt_of_lt_of_le hs₀.1 hs.1, hs.2, hfs⟩
  choose! sC hsC using hsC
  -- the approach
  set σn : ℕ → Finset V → ℝ := fun n K => if K ∈ 𝒞 then sC n K else b n with hσndef
  have hσnr : ∀ n K, 0 < σn n K ∧ σn n K < 1 := fun n K => by
    simp only [hσndef]
    split_ifs with hK
    · exact ⟨(hsC n K hK).1, lt_of_le_of_lt (hsC n K hK).2.1 (hb1 n)⟩
    · exact ⟨hb0 n, hb1 n⟩
  have hNC : ∀ n, ∀ C ∈ 𝒞, ∑ S ∈ C, G.expectedCharge γ (L (σn n)) S = tgt n C := by
    intro n C hC
    rw [← (hsC n C hC).2.2]
    refine Finset.sum_congr rfl fun S hS => hloc C hC _ _ (fun K hK => ?_) S hS
    simp only [hσndef, Function.update_apply]
    rcases hK with hK | rfl
    · have hKC : K ≠ C := fun h => hK (h ▸ hC)
      simp only [if_neg hK, if_neg hKC, hσ0def]
    · simp [hC]
  refine ⟨fun n => L (σn n), fun n => hL _ fun K _ _ => hσnr n K, ?_, fun C hC => ?_⟩
  · -- the laws converge to `Q`
    have hb : Tendsto b atTop (𝓝 0) := by
      simp only [hbdef]
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hσn0 : ∀ K, Tendsto (fun n => σn n K) atTop (𝓝 0) := fun K => by
      simp only [hσndef]
      split_ifs with hK
      · exact squeeze_zero (fun n => (hsC n K hK).1.le) (fun n => (hsC n K hK).2.1) hb
      · exact hb
    have hL0 : L 0 = Q := funext fun T => hLzero 0 T rfl
    exact hL0 ▸ (hLc.tendsto 0).comp (tendsto_pi_nhds.2 hσn0)
  · -- the block fractions converge to `μ`
    have hfrac : ∀ n, (∑ S ∈ C, G.expectedCharge γ (L (σn n)) S) /
        ∑ C' ∈ 𝒞, ∑ S ∈ C', G.expectedCharge γ (L (σn n)) S =
        (μ C + 1 / ((n : ℝ) + 1)) / (1 + 𝒞.card * (1 / ((n : ℝ) + 1))) := fun n => by
      rw [hNC n C hC, Finset.sum_congr rfl fun C' hC' => hNC n C' hC']
      simp only [htgtdef]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hμ1, Finset.sum_const, nsmul_eq_mul,
        mul_div_mul_right _ _ (hTn0 n).ne']
    simp only [hfrac]
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim := (tendsto_const_nhds (x := μ C)).add h |>.div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h.const_mul (𝒞.card : ℝ))) (by norm_num)
    rw [add_zero, mul_zero, add_zero, div_one] at hlim
    exact hlim

/-- **The hull theorem: every point of the hull is reached.** Let `G` be productive, `γ` a positive
charge, `Q` proper and strictly positive with `ρ(M_Q) ≤ 1`, `R` a rule, and `𝒞` the nonempty family
of the critical components maximal for `R`, with a wall direction `y C` for each, a right Perron
vector on `C` extended by `M_Q` to the rules reachable from `R`. Every point `a` of the convex hull
of the rows `n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, `C ∈ 𝒞`, is the limit of the read-off share
vectors at `R` along some sequence of proper subcritical laws converging to `Q`. Here `n_R` is the
number of productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem exists_tendsto_chartInv_of_mem_convexHull (hprod : G.Productive)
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
    {a : G.Production R → ℝ}
    (ha : a ∈ convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
      (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V)))) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsSubcriticalLaw (P n)) ∧
      Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n (p : G.Production R) => G.chartInv γ (P n) R p) atTop (𝓝 a) := by
  classical
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  set W : Finset V → G.Production R → ℝ := fun C p => G.n R * Q R p *
    (∑ S, (G.mult R p S : ℝ) * y C S) / y C R with hWdef
  -- coefficients on `𝒞` for the point `a`
  rw [show W '' (𝒞 : Set (Finset V)) = ((𝒞.image W : Finset _) : Set _) by
    rw [Finset.coe_image], Finset.mem_convexHull'] at ha
  obtain ⟨wt, hwt0, hwt1, hwta⟩ := ha
  set cnt : Finset V → ℝ := fun C => ((𝒞.filter fun C' => W C' = W C).card : ℝ) with hcntdef
  have hcnt : ∀ C ∈ 𝒞, 0 < cnt C := fun C hC => by
    simp only [hcntdef]
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, rfl⟩⟩)
  set lam : Finset V → ℝ := fun C => wt (W C) / cnt C with hlamdef
  have hfib : ∀ {β : Type _} [AddCommMonoid β] [Module ℝ β] (F : (G.Production R → ℝ) → β),
      ∑ v ∈ 𝒞.image W, wt v • F v = ∑ C ∈ 𝒞, lam C • F (W C) := by
    intro β _ _ F
    refine Finset.sum_image' _ fun C hC => ?_
    rw [Finset.sum_congr rfl fun C' hC' => by
        have hW := (Finset.mem_filter.1 hC').2
        change (wt (W C') / cnt C') • F (W C') = (wt (W C) / cnt C) • F (W C)
        simp only [hcntdef, hW], Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hc := (hcnt C hC).ne'
    simp only [hcntdef] at hc ⊢
    rw [mul_div_cancel₀ _ hc]
  have hlam0 : ∀ C ∈ 𝒞, 0 ≤ lam C := fun C hC =>
    div_nonneg (hwt0 _ (Finset.mem_image_of_mem W hC)) (hcnt C hC).le
  have hlam1 : ∑ C ∈ 𝒞, lam C = 1 := by
    have := hfib (β := ℝ) fun _ => 1
    simp only [smul_eq_mul, mul_one] at this
    rw [← this, hwt1]
  have hlama : ∑ C ∈ 𝒞, lam C • W C = a := by
    have h := hfib (β := G.Production R → ℝ) fun v => v
    rw [← hwta, h]
  -- the wall directions at `R`
  have hRD : R ∈ Condensation.downClosure G R :=
    mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl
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
    obtain ⟨hCc, -, S₀, hS₀C, hRS₀⟩ := h1 C hC
    exact (wallDirection_nonneg_and_pos hCc (fun T _ p => hQ T p) (hsubU C hC) (hy C hC)).2 R
      hRD ⟨S₀, hS₀C, hRS₀⟩
  have hσ : ∀ C ∈ 𝒞, 0 < ∑ S ∈ C, y C S := fun C hC => by
    obtain ⟨-, -, S₀, hS₀C, -⟩ := h1 C hC
    exact Finset.sum_pos (fun S hS => (hy C hC).1.1 S hS) ⟨S₀, hS₀C⟩
  set yh : Finset V → ℝ := fun C => y C R / ∑ S' ∈ C, y C S' with hyhdef
  have hyh : ∀ C ∈ 𝒞, 0 < yh C := fun C hC => div_pos (hyR C hC) (hσ C hC)
  -- the block coefficients that produce the point `a`
  set Z := ∑ C ∈ 𝒞, lam C / yh C with hZdef
  have hZ : 0 < Z := by
    obtain ⟨C₁, hC₁, hl₁⟩ : ∃ C ∈ 𝒞, 0 < lam C := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hlam1] at this
      exact absurd this (by norm_num)
    exact lt_of_lt_of_le (div_pos hl₁ (hyh C₁ hC₁)) (Finset.single_le_sum
      (f := fun C => lam C / yh C) (fun C hC => div_nonneg (hlam0 C hC) (hyh C hC).le) hC₁)
  set μ : Finset V → ℝ := fun C => lam C / yh C / Z with hμdef
  have hμ0 : ∀ C ∈ 𝒞, 0 ≤ μ C := fun C hC =>
    div_nonneg (div_nonneg (hlam0 C hC) (hyh C hC).le) hZ.le
  have hμ1 : ∑ C ∈ 𝒞, μ C = 1 := by
    simp only [hμdef]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hμyh : ∀ C ∈ 𝒞, μ C * yh C = lam C / Z := fun C hC => by
    simp only [hμdef]
    field_simp [(hyh C hC).ne']
  have hzR : ∑ C ∈ 𝒞, μ C * yh C = 1 / Z := by
    rw [Finset.sum_congr rfl hμyh, ← Finset.sum_div, hlam1]
  -- the approach
  obtain ⟨P, hPsafe, hPQ, hfrac⟩ := exists_safe_approach_tendsto_blockFraction hprod hγ hQp
    hQ hcrit (fun C hC => ⟨(h1 C hC).1, (h1 C hC).2.1⟩) h2 hμ0 hμ1
  refine ⟨P, hPsafe, hPQ, tendsto_pi_nhds.2 fun p => ?_⟩
  have hA := tendsto_chartInv_of_tendsto_blockFraction hγ h𝒞ne h1 h2
    (fun T _ q => hQ T q) h3 (fun T _ q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hPQ T) q)
    (Eventually.of_forall hPsafe) hy hfrac p
  have hlim := congrFun (wallShare_eq_sum_smul (Q := Q) (R := R) (μ := μ)
    (fun C hC => (hyR C hC).ne') (fun C hC => (hσ C hC).ne')) p
  simp only at hlim
  rw [hlim] at hA
  convert hA using 2
  rw [← hlama, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun C hC => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  change lam C = μ C * yh C / ∑ C' ∈ 𝒞, μ C' * yh C'
  rw [hμyh C hC, hzR]
  field_simp

end Skeleton

end PricedGrammars
