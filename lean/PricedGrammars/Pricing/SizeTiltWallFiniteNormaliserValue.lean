/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.SizeTiltLimitPerronData
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.SafeTiltWall
import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.Pricing.SizeTiltLimitCutSkeletonValue
import PricedGrammars.Pricing.WallDirections

/-!
# The value of the wall limit at a rule whose normaliser stays finite

Let `P` be a safe law with a finite radius `x_P` and `R` a rule whose normaliser stays finite at
`x_P`. The tilt `P^{(x_P)}` is a proper law on the rules `R` reaches, and `P^{(x)}` is its tilt
at `x/x_P` there. Where the restricted tilt is critical, the value of the limit of the shares
read from `P^{(x)}` as `x ↑ x_P` is the value of the wall limit of a critical law as the
parameter reaches one. This module extends the restricted tilt to a critical law on the whole
skeleton and reads the value theorem there, on either arm of the cut flag.

## Main results

* `Skeleton.sizeTransform_congr_of_reach` — the size transform at a rule reads the rows only on
  the rules it reaches.
* `Skeleton.sizeTiltRows_congr_of_reach` — so does the size tilt.
* `Skeleton.tendsto_sizeTiltRows_wall_of_reach` — at every rule that a rule with a finite
  normaliser reaches, the rows of the size tilt tend to the rows of the tilt at the radius.
* `Skeleton.cutIf_sizeWall_finite_normaliser_value` — at a rule whose normaliser stays finite at
  the radius, where the restricted tilt is critical, the shares read on `G.cutIf cut` from the
  size tilts have the limit of the value theorem: Perron data, one solved-charge amplitude,
  positive second
  moments, and at every rule `R'` reached from `R` that reaches a critical component of
  `G.cutIf cut`, with `β_{R'} > 0`, the share of every production tends to
  `n_{R'} Q(p|R') Σ_S c_p(S) β_S / β_{R'}`, with `Q` the tilt at the radius.

## Modeling decisions

* The tilt at the radius is a proper law only on the rules `R` reaches, so the data of the value
  theorem (`ℓ, v, β`, the second moments) are those of a critical law `Q` on the whole skeleton
  that agrees with the tilt on the rules `R` reaches and equals the safe law elsewhere; the
  critical components of `Q` are those of the tilt that `R` reaches.
* "Critical" for the restricted tilt: a cyclic component reachable from `R` whose block has
  radius one. The uncut arm assumes, as the uncut value theorem does, that no critical component
  reaches another; the cut arm needs no such hypothesis.

## Scope

An admissible grammar, a safe law with a finite radius, a rule with a finite normaliser at it.

## Tags

size tilt, wall, critical component, share vector, restricted tilt
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The size transform at a rule reads the rows only on the rules it reaches.** -/
theorem sizeTransform_congr_of_reach {Q Q' : G.ProdFun} {R : V}
    (h : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p, Q T p = Q' T p) (z : ℝ) :
    BranchingGap.sizeTransform G Q z R = BranchingGap.sizeTransform G Q' z R := by
  classical
  unfold BranchingGap.sizeTransform
  refine tsum_congr fun τ => ?_
  rw [Skeleton.prob_congr_of_reachClosed
    (D := Finset.univ.filter fun T => Relation.ReflTransGen (Condensation.Refs G) R T)
    (fun T hT p S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact hT.tail ⟨p, hS⟩)
    (fun T hT p => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact h T hT p) τ (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl)]

omit [DecidableEq V] in
/-- **The size tilt at a rule reads the rows only on the rules it reaches.** -/
theorem sizeTiltRows_congr_of_reach {Q Q' : G.ProdFun} {R : V}
    (h : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p, Q T p = Q' T p) (y : ℝ)
    {T : V} (hT : Relation.ReflTransGen (Condensation.Refs G) R T) (p : G.Production T) :
    G.sizeTiltRows Q y T p = G.sizeTiltRows Q' y T p := by
  rw [sizeTiltRows_apply, sizeTiltRows_apply, h T hT p,
    sizeTransform_congr_of_reach (fun U hU q => h U (hT.trans hU) q) y]
  congr 2
  refine Finset.prod_congr rfl fun S _ => ?_
  by_cases hm : G.mult T p S = 0
  · rw [hm, pow_zero, pow_zero]
  · rw [sizeTransform_congr_of_reach (fun U hU q => h U ((hT.tail ⟨p, hm⟩).trans hU) q) y]

/-- Reaching in the skeleton chosen by the cut flag is reaching in `G`. -/
theorem reflTransGen_of_cutIf {cut : Bool} {T S : V}
    (h : Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) :
    Relation.ReflTransGen (Condensation.Refs G) T S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail (refs_of_refs_cutIf h')

/-- Let `D` be a set of rules closed under references, `P` a proper, strictly positive, subcritical
law, and `Pt` rows that are strictly positive with row sum one at the rules of `D`, with radius at
most one on the component of every rule of `D` and with a critical component meeting `D`. Then the
rows equal to `Pt` on `D` and to `P` elsewhere are a proper, strictly positive law `Q` with
`ρ(M_Q) = 1`, and every critical component of `Q` is a critical component of `Pt` meeting `D`. -/
private theorem exists_isPositiveLaw_extension_realRadius_eq_one {D : Set V}
    (hD : ∀ T ∈ D, ∀ U, Condensation.Refs G T U → U ∈ D) {P Pt : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPs : G.IsSubcriticalLaw P)
    (hPtpos : ∀ T ∈ D, ∀ p : G.Production T, 0 < Pt T p)
    (hPtsum : ∀ T ∈ D, ∑ p, Pt T p = 1)
    (hle : ∀ T ∈ D, (G.meanMatrix Pt).componentRadius (Condensation.component G T) ≤ 1)
    (hcrit : ∃ C, IsCriticalComponent G Pt C ∧ ∃ T ∈ C, T ∈ D) :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1 ∧
      (∀ T ∈ D, Q T = Pt T) ∧
      ∀ C, IsCriticalComponent G Q C → IsCriticalComponent G Pt C ∧ ∃ T ∈ C, T ∈ D := by
  classical
  set Q : G.ProdFun := fun T p => if T ∈ D then Pt T p else P T p with hQdef
  have hQD : ∀ T ∈ D, Q T = Pt T := fun T hT => funext fun p => if_pos hT
  have hQN : ∀ T ∉ D, Q T = P T := fun T hT => funext fun p => if_neg hT
  have hQpos : G.IsPositiveLaw Q := fun T p => by
    by_cases hT : T ∈ D
    · rw [hQD T hT]; exact hPtpos T hT p
    · rw [hQN T hT]; exact hPpos T p
  have hQnn : ∀ T (p : G.Production T), 0 ≤ Q T p := fun T p => (hQpos T p).le
  have hQp : G.IsProperLaw Q := ⟨hQnn, fun T => by
    by_cases hT : T ∈ D
    · rw [hQD T hT]; exact hPtsum T hT
    · rw [hQN T hT]; exact hPp.2 T⟩
  have hclo : ∀ T U, Relation.ReflTransGen (Condensation.Refs G) T U → T ∈ D → U ∈ D := by
    intro T U h hT
    induction h with
    | refl => exact hT
    | tail _ h' ih => exact hD _ ih _ h'
  have hcompD : ∀ T ∈ D, ∀ S ∈ Condensation.component G T, S ∈ D :=
    fun T hT S hS => hclo T S (CensusShape.reflTransGen_of_mem_comp' hS) hT
  have hcompN : ∀ T ∉ D, ∀ S ∈ Condensation.component G T, S ∉ D :=
    fun T hT S hS hSD => hT (hclo S T (CensusShape.reflTransGen_of_mem_component hS) hSD)
  have hblockD : ∀ C : Finset V, (∀ S ∈ C, S ∈ D) →
      (G.meanMatrix Q).componentRadius C = (G.meanMatrix Pt).componentRadius C := fun C hC => by
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq,
      blockOn_meanMatrix_congr_of_eqOn fun T hT => hQD T (hC T hT)]
  have hblockN : ∀ C : Finset V, (∀ S ∈ C, S ∉ D) →
      (G.meanMatrix Q).componentRadius C = (G.meanMatrix P).componentRadius C := fun C hC => by
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq,
      blockOn_meanMatrix_congr_of_eqOn fun T hT => hQN T (hC T hT)]
  have hρP : (G.meanMatrix P).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 hPs
  have hPle : ∀ C : Finset V, (G.meanMatrix P).componentRadius C < 1 := fun C =>
    (Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hPp.1) C).trans_lt hρP
  have hcr : ∀ T, (G.meanMatrix Q).componentRadius (Condensation.component G T) ≤ 1 := fun T => by
    by_cases hT : T ∈ D
    · rw [hblockD _ (hcompD T hT)]; exact hle T hT
    · rw [hblockN _ (hcompN T hT)]; exact (hPle _).le
  obtain ⟨C0, hC0, T0, hT0C, hT0D⟩ := hcrit
  have : Nonempty V := ⟨T0⟩
  have hrad : (G.meanMatrix Q).realRadius = 1 := by
    rw [realRadius_meanMatrix_eq_iSup_componentRadius G hQnn]
    refine le_antisymm (ciSup_le hcr) ?_
    have hcomp0 : Condensation.component G T0 = C0 :=
      CensusShape.component_eq_of_mem_cycComponents hC0.1 hT0C
    calc (1 : ℝ) = (G.meanMatrix Q).componentRadius (Condensation.component G T0) := by
          rw [hblockD _ (hcompD T0 hT0D), hcomp0]; exact hC0.2.symm
      _ ≤ _ := le_ciSup (f := fun T => (G.meanMatrix Q).componentRadius
            (Condensation.component G T)) (Set.finite_range _).bddAbove T0
  refine ⟨Q, hQp, hQpos, hrad, hQD, ?_⟩
  rintro C ⟨hC, hr⟩
  obtain ⟨T, -, rfl⟩ := (Condensation.mem_cycComponents G _).1 hC
  have hT : T ∈ D := by
    by_contra hT
    rw [hblockN _ (hcompN T hT)] at hr
    exact (hPle _).ne hr
  rw [hblockD _ (hcompD T hT)] at hr
  exact ⟨⟨hC, hr⟩, T, Condensation.mem_component_self G T, hT⟩

/-- **The rows of the size tilt converge to the tilt at the radius, at the rules a finite-normaliser
rule reaches.** On a productive skeleton let `P` be proper, strictly positive and subcritical with a
finite radius `x_P` of the size series from a rule `s`, and `R` a rule whose normaliser stays finite
at `x_P`. Then at every rule `T` that `R` reaches and every production `p` of `T`, the row
`P^{(x)}(p|T)` tends to `P^{(x_P)}(p|T)` as `x ↑ x_P`; the limit row is the tilt at `x_P` itself. -/
theorem tendsto_sizeTiltRows_wall_of_reach {s : V} (hprod : G.Productive) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R : V}
    (hR : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R ≠ ⊤) {T : V}
    (hT : Relation.ReflTransGen (Condensation.Refs G) R T) (p : G.Production T) :
    Tendsto (fun x => G.sizeTiltRows P x T p) (𝓝[<] (G.sizeWall P s).toReal)
      (𝓝 (G.sizeTiltRows P (G.sizeWall P s).toReal T p)) := by
  have hxP : 0 < (G.sizeWall P s).toReal := toReal_sizeWall_pos hP.1.1 hinf
  have hfin : ∀ S, Relation.ReflTransGen (Condensation.Refs G) R S →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal S ≠ ⊤ := fun S h =>
    sizeTransform_ne_top_of_reach_start hprod hP.2.1 hxP hR
      (Relation.reflTransGen_iff_eq_or_transGen.1 h)
  exact tendsto_sizeTiltRows_apply_nhdsLT (fun T' p' => (hP.2.1 T' p').le) hxP
    (fun S hS => hfin S (by rcases hS with rfl | h; exacts [hT, hT.tail h]))
    (BranchingGap.sizeTransform_pos hprod hP.2.1 hxP T).ne' p

/-- **The value of the wall limit at a rule whose normaliser stays finite**, on either arm. On an
admissible grammar let `P` be proper, strictly positive and subcritical with a finite radius `x_P`
of the size series from `s`, and `R` a rule whose normaliser stays finite at `x_P`; write `Pt` for
the tilt at `x_P`. If the tilt restricted to the rules `R` reaches is critical (some cyclic
component reachable from `R` has block radius one), and, on the uncut arm, no critical component of
`Pt` reachable from `R` reaches another, then `Pt` extends to a proper strictly positive law `Q` on
`G` with `ρ(M_Q) = 1`, equal to `Pt` on the rules `R` reaches, whose critical components all meet
those rules; and the value theorem holds for `Q` on `G.cutIf cut`: Perron data `ℓ, v`, one
solved-charge amplitude `β`, positive second moments, and at every rule `R'` reached from `R` that
reaches a critical component the shares read from the size tilts of `P` tend, as `x ↑ x_P`, to
`n_{R'} Pt(p|R') Σ_S c_p(S) β_S / β_{R'}`, with `β_{R'} > 0`. -/
theorem cutIf_sizeWall_finite_normaliser_value {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R : V}
    (hR : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R ≠ ⊤)
    (hcrit : ∃ C, IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C ∧
      ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T)
    (hgen : cut = false → ∀ C C',
      IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C →
      IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C' →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T) →
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1 ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p : G.Production T,
        Q T p = G.sizeTiltRows P (G.sizeWall P s).toReal T p) ∧
      (∀ C, IsCriticalComponent G Q C →
        ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∃ ℓ v β : V → ℝ, IsPerronData (G.cutIf cut) Q ℓ v ∧
        IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β ∧
        (∀ β', IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β' → β' = β) ∧
        (∀ C, IsCriticalComponent (G.cutIf cut) Q C → 0 < (G.cutIf cut).secondMoment Q C ℓ v) ∧
        ∀ {R' : V}, Relation.ReflTransGen (Condensation.Refs G) R R' →
          (G.cutIf cut).ReachesCritical Q R' → 0 < β R' ∧ ∀ p : G.Production R',
            Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R' p)
              (𝓝[<] (G.sizeWall P s).toReal)
              (𝓝 (((G.cutIf cut).n R' : ℝ) * G.sizeTiltRows P (G.sizeWall P s).toReal R' p *
                (∑ S, ((G.cutIf cut).mult R' p S : ℝ) * β S) / β R')) := by
  classical
  have hprod := hadm.productive
  set xP := (G.sizeWall P s).toReal with hxPdef
  set Pt := G.sizeTiltRows P xP with hPtdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hfinG : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      BranchingGap.sizeTransform G P xP T ≠ ⊤ := fun T h =>
    sizeTransform_ne_top_of_reach_start hprod hP.2.1 hxP hR
      (Relation.reflTransGen_iff_eq_or_transGen.1 h)
  have hne : ∀ T, BranchingGap.sizeTransform G P xP T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hP.2.1 hxP T).ne'
  have hloc : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      ∀ S, (S = T ∨ Condensation.Refs G T S) → BranchingGap.sizeTransform G P xP S ≠ ⊤ :=
    fun T hT S hS => hfinG S (by rcases hS with rfl | h; exacts [hT, hT.tail h])
  have hPtpos : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      ∀ p : G.Production T, 0 < Pt T p := fun T hT p => by
    rw [hPtdef, sizeTiltRows_apply]
    refine div_pos (mul_pos (mul_pos (hP.2.1 T p) hxP) (Finset.prod_pos fun S _ => ?_))
      (ENNReal.toReal_pos (hne T) (hfinG T hT))
    by_cases hm : G.mult T p S = 0
    · simp [hm]
    · exact pow_pos (ENNReal.toReal_pos (hne S) (hloc T hT S (Or.inr ⟨p, hm⟩))) _
  have hconv : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p : G.Production T,
      Tendsto (fun x => G.sizeTiltRows P x T p) (𝓝[<] xP) (𝓝 (Pt T p)) := fun T hT p =>
    tendsto_sizeTiltRows_wall_of_reach hprod hP hinf hR hT p
  have hsafeG : ∀ᶠ x in 𝓝[<] xP, G.IsProperLaw (G.sizeTiltRows P x) ∧
      G.IsPositiveLaw (G.sizeTiltRows P x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows P x) := by
    filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
    obtain ⟨h1, h2, h3, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s hprod
      hadm.preconditioned P hP.1 hP.2.1 hP.2.2 x hx.1
      (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2)
    exact ⟨h1, h2, h3⟩
  obtain ⟨hprop, htt, -, -⟩ := cutIf_sizeWall_finite_normaliser_limits hadm cut hP hinf hR
  -- the extension of the restricted tilt by the safe law
  have : Nonempty V := ⟨R⟩
  obtain ⟨Q, hQp, hQpos, hrad, hQD, hcritD⟩ := exists_isPositiveLaw_extension_realRadius_eq_one
    (D := {T | Relation.ReflTransGen (Condensation.Refs G) R T}) (fun T hT U h => hT.tail h)
    hP.1 hP.2.1 hP.2.2 (fun T hT => hPtpos T hT) (fun T hT => (hprop T hT).2)
    (fun T hT => componentRadius_meanMatrix_le_one_of_tendsto (G := G)
      (fun T' hT' q => hconv T' (hT.trans (CensusShape.reflTransGen_of_mem_comp' hT')) q)
      (hsafeG.mono fun _ h => ⟨h.1.1, h.2.2⟩)) hcrit
  have hgenQ : cut = false → ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' →
      C ≠ C' → ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T' := by
    intro hc C C' hC hC' hne'
    obtain ⟨h1, hT⟩ := hcritD C hC
    obtain ⟨h1', hT'⟩ := hcritD C' hC'
    exact hgen hc _ _ h1 h1' hT hT' hne'
  obtain ⟨ℓ, v, β, hperron, hβ, huniq, hsm, hval⟩ :=
    tendsto_chartInv_cutIf_sizeTiltRows_value cut hadm hQp hQpos hrad hgenQ
  refine ⟨Q, hQp, hQpos, hrad, fun T hT p => congrFun (hQD T hT) p, fun C hC => (hcritD C hC).2,
    ℓ, v, β, hperron, hβ, huniq, hsm, ?_⟩
  intro R' hRR' hRc
  obtain ⟨hβpos, hlim⟩ := hval hRc
  refine ⟨hβpos, fun p => ?_⟩
  have hdiv : Tendsto (fun x : ℝ => x / xP) (𝓝[<] xP) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun x : ℝ => x / xP) (𝓝 xP) (𝓝 (xP / xP)) :=
        (continuous_id.div_const xP).tendsto xP
      rw [div_self hxP.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (div_lt_one hxP).2 hx
  have h1 := (hlim p).comp hdiv
  rw [congrFun (hQD R' hRR') p] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
  simp only [Function.comp]
  refine chartInv_congr_of_eqOn_downClosure (G.cutIf cut) (R := R') (fun T hT q => ?_) R' ?_ p
  · have hTR : Relation.ReflTransGen (Condensation.Refs G) R T :=
      hRR'.trans (reflTransGen_of_cutIf (mem_downClosure_iff_reflTransGen.1 hT))
    rw [htt x hx T hTR q,
      sizeTiltRows_congr_of_reach (fun U hU r => (congrFun (hQD U hU) r).symm) _ hTR q]
  · exact mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl

end Skeleton

end PricedGrammars

end
