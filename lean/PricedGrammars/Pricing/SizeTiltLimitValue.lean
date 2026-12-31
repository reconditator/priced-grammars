/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.SizeTiltLimitMiddle
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.SizeTiltLimitAmplitude
import PricedGrammars.Pricing.SizeTiltLimitBelow
import PricedGrammars.Pricing.SizeTiltLimitCritical
import PricedGrammars.Pricing.WallDirectionLimits

/-!
# The limit of the size tilt's shares at a critical law, by charge amplitudes

At a critical proper strictly positive law `Q` (wall at one) on an admissible grammar in which no
critical component reaches another, the read-off shares of the size tilt converge, as `x ↑ 1`, at
a rule `R` that reaches a critical component, to `n_R·Q(p|R)·Σ_S c_p(S)β_S/β_R`, where `β` is
`½·a_C·c̄_C·v_C` on each critical component `C` (square-root amplitude times mean charge per
node), zero at a rule reaching none, and the linear extension elsewhere.

## Main results

* `Skeleton.tendsto_chartInv_sizeTiltRows_generic_value` — the value, proved from the lemmas
  below, the square-root amplitude of `PricedGrammars.Pricing.SizeTiltLimitAmplitude` and the
  vanishing limit of `PricedGrammars.Pricing.SizeTiltLimitCritical`.
* `Skeleton.tendsto_sqrt_mul_expectedCharge_sizeTiltRows` — `√(1 − x)·Γ_x(S) → β(S)` at every
  rule, assembled from the critical, lower and middle cases.
* `Skeleton.beta_pos_of_reachesCritical` — `β(R) > 0` at every rule reaching a critical
  component; `Skeleton.amplitude_mul_meanChargePerNode_pos` — `½·a_C·c̄_C > 0`.
* `Skeleton.secondMoment_pos_of_isCriticalComponent` (on a productive skeleton),
  `Skeleton.tendsto_expectedCharge_sizeTiltRows_of_not_reachesCritical` and
  `Skeleton.tendsto_sqrt_mul_expectedCharge_of_middle` — the second moment of a critical
  component, the lower expected charges and the middle rules.
* `Skeleton.tendsto_sqrt_mul_expectedCharge_of_isCriticalComponent` — the square-root amplitude
  of the expected charge on a critical component, from
  `Skeleton.tendsto_sqrt_mul_expectedCharge_of_amplitude`.
* `Skeleton.tendsto_chartInv_sizeTiltRows_no_critical` — the clause at a rule reaching no
  critical component, from the library.

## Modeling decisions

* `ℓ, v : V → ℝ` hold the left and right Perron vectors of every critical block at once (the
  blocks are disjoint); `β` is given by its defining equations, which determine it.
* `outsideCharge γ Q C R` is the `Q`-mean, over the productions of `R`, of the production's charge
  plus the expected charge of the subtrees it starts outside `C` (`d^γ_R`); `d^1` is the same at the
  unit charge. It is the charge per node of the effective charge on `C`
  (`Skeleton.outsideCharge_eq_chargePerNode`).
* `secondMoment` is `⟨ℓ, F''[v,v]⟩` of the generating map restricted to `C`.
* The read-off is taken after scaling every expected charge by `√(1 − x)`; the production's own
  charge then drops out of the limit.

## Scope

The positivity of the second moment is proved here on a productive skeleton only. The non-generic
case (a critical component above another) is not stated.

## Tags

size tilt, critical component, amplitude, share vector
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The charge `d^γ_R`: at a rule `R` of `C`, the expected charge produced at an `R`-node outside
the subtrees in `C`: the production's charge plus the expected charge of the subtrees it starts at
rules outside `C`. -/
noncomputable def outsideCharge (G : Skeleton V) (γ Q : G.ProdFun) (C : Finset V) (R : V) : ℝ :=
  ∑ p : G.Production R, Q R p *
    (γ R p + ∑ S ∈ Finset.univ.filter (· ∉ C), (G.mult R p S : ℝ) * G.expectedCharge γ Q S)

/-- **The charge outside a component is the charge per node of the effective charge**: `d^γ_R` is
the charge per node, at `R`, of the effective charge on `C` at the expected charges. -/
theorem outsideCharge_eq_chargePerNode (γ Q : G.ProdFun) (C : Finset V) :
    G.outsideCharge γ Q C =
      G.chargePerNode (G.effectiveCharge γ (G.expectedCharge γ Q) C) Q := by
  funext R
  simp only [outsideCharge, chargePerNode, effectiveCharge_apply, Finset.compl_eq_univ_sdiff,
    Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The second moment `⟨ℓ, F''[v,v]⟩` on `C`. -/
noncomputable def secondMoment (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (ℓ v : V → ℝ) : ℝ :=
  ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
    (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T

/-- The square-root amplitude `a_C = √(2⟨ℓ,d¹⟩/⟨ℓ,F''[v,v]⟩)`. JUNK VALUES: `0` where
`⟨ℓ,F''[v,v]⟩ = 0` and where the radicand is negative. -/
noncomputable def amplitude (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (ℓ v : V → ℝ) : ℝ :=
  Real.sqrt (2 * (∑ R ∈ C, ℓ R * G.outsideCharge G.unitCharge Q C R) / G.secondMoment Q C ℓ v)

/-- The mean charge per node `c̄_C = ⟨ℓ,d^γ⟩/⟨ℓ,d¹⟩`. JUNK VALUE: `0` where `⟨ℓ,d¹⟩ = 0`. -/
noncomputable def meanChargePerNode (G : Skeleton V) (γ Q : G.ProdFun) (C : Finset V)
    (ℓ : V → ℝ) : ℝ :=
  (∑ R ∈ C, ℓ R * G.outsideCharge γ Q C R) / ∑ R ∈ C, ℓ R * G.outsideCharge G.unitCharge Q C R

omit [Fintype V] in
/-- Two occurrences among the rules of `C` give a positive term of the second moment. -/
theorem exists_pos_mul_sub_of_two_le_sum (C : Finset V) (f : V → ℕ)
    (h : 2 ≤ ∑ S ∈ C, f S) :
    ∃ S ∈ C, ∃ T ∈ C, 0 < (f S : ℝ) * ((f T : ℝ) - if S = T then 1 else 0) := by
  classical
  have hne : ∑ S ∈ C, f S ≠ 0 := by omega
  obtain ⟨S, hS, hfS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases h2 : 2 ≤ f S
  · refine ⟨S, hS, S, hS, ?_⟩
    simp only [if_true]
    have : (2 : ℝ) ≤ f S := by exact_mod_cast h2
    nlinarith
  · have h1 : f S = 1 := by omega
    have hrest : ∑ T ∈ C.erase S, f T ≠ 0 := by
      have := Finset.add_sum_erase C f hS
      omega
    obtain ⟨T, hT, hfT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
    have hTS : S ≠ T := fun e => (Finset.mem_erase.1 hT).1 e.symm
    refine ⟨S, hS, T, Finset.mem_of_mem_erase hT, ?_⟩
    simp only [if_neg hTS, h1, Nat.cast_one, sub_zero, one_mul]
    exact_mod_cast Nat.pos_of_ne_zero hfT

/-- **A critical component branches**: on a productive skeleton, at a proper strictly positive law,
the second moment `⟨ℓ, F''[v,v]⟩` of a critical component is positive for `ℓ`, `v` positive on `C`
and fixed there, on the left and on the right, by the block of `M_Q`. -/
theorem secondMoment_pos_of_isCriticalComponent (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : IsCriticalComponent G Q C) {ℓ v : V → ℝ}
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R) :
    0 < G.secondMoment Q C ℓ v := by
  classical
  -- one production with two occurrences in `C` makes the second moment positive
  have key : (∃ R ∈ C, ∃ p : G.Production R, 2 ≤ ∑ S ∈ C, G.mult R p S) →
      0 < G.secondMoment Q C ℓ v := by
    rintro ⟨R₀, hR₀, p₀, h2⟩
    obtain ⟨S₀, hS₀, T₀, hT₀, hpos⟩ := exists_pos_mul_sub_of_two_le_sum C (G.mult R₀ p₀) h2
    have hg : ∀ R p, ∀ S ∈ C, ∀ T ∈ C, 0 ≤ (G.mult R p S : ℝ) *
        ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T := by
      intro R p S hS T hT
      have hvS := (hperron S hS).2.1
      have hvT := (hperron T hT).2.1
      have h0 : 0 ≤ (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) := by
        by_cases e : S = T
        · subst e
          simp only [if_true]
          rcases Nat.eq_zero_or_pos (G.mult R p S) with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ G.mult R p S := by exact_mod_cast h
            nlinarith
        · simp only [if_neg e, sub_zero]
          positivity
      have := mul_nonneg (mul_nonneg h0 hvS.le) hvT.le
      linarith
    have hin : ∀ R p, 0 ≤ ∑ S ∈ C, ∑ T ∈ C, (G.mult R p S : ℝ) *
        ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T := fun R p =>
      Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun T hT => hg R p S hS T hT
    have hin0 : 0 < ∑ S ∈ C, ∑ T ∈ C, (G.mult R₀ p₀ S : ℝ) *
        ((G.mult R₀ p₀ T : ℝ) - if S = T then 1 else 0) * v S * v T := by
      have h1 : 0 < (G.mult R₀ p₀ S₀ : ℝ) * ((G.mult R₀ p₀ T₀ : ℝ) -
          if S₀ = T₀ then 1 else 0) * v S₀ * v T₀ :=
        mul_pos (mul_pos hpos (hperron S₀ hS₀).2.1) (hperron T₀ hT₀).2.1
      refine lt_of_lt_of_le h1 (le_trans ?_ (Finset.single_le_sum (f := fun S => ∑ T ∈ C,
        (G.mult R₀ p₀ S : ℝ) * ((G.mult R₀ p₀ T : ℝ) - if S = T then 1 else 0) * v S * v T)
        (fun S hS => Finset.sum_nonneg fun T hT => hg R₀ p₀ S hS T hT) hS₀))
      exact Finset.single_le_sum (f := fun T => (G.mult R₀ p₀ S₀ : ℝ) *
        ((G.mult R₀ p₀ T : ℝ) - if S₀ = T then 1 else 0) * v S₀ * v T)
        (fun T hT => hg R₀ p₀ S₀ hS₀ T hT) hT₀
    have hmid : ∀ R, 0 ≤ ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
        (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T :=
      fun R => Finset.sum_nonneg fun p _ => mul_nonneg (hQ R p).le (hin R p)
    have hmid0 : 0 < ∑ p : G.Production R₀, Q R₀ p * ∑ S ∈ C, ∑ T ∈ C,
        (G.mult R₀ p S : ℝ) * ((G.mult R₀ p T : ℝ) - if S = T then 1 else 0) * v S * v T := by
      refine lt_of_lt_of_le (mul_pos (hQ R₀ p₀) hin0) (Finset.single_le_sum (f := fun p =>
        Q R₀ p * ∑ S ∈ C, ∑ T ∈ C, (G.mult R₀ p S : ℝ) *
          ((G.mult R₀ p T : ℝ) - if S = T then 1 else 0) * v S * v T)
        (fun p _ => mul_nonneg (hQ R₀ p).le (hin R₀ p)) (Finset.mem_univ p₀))
    unfold secondMoment
    refine lt_of_lt_of_le (mul_pos (hperron R₀ hR₀).1 hmid0) ?_
    exact Finset.single_le_sum (f := fun R => ℓ R * ∑ p : G.Production R, Q R p *
      ∑ S ∈ C, ∑ T ∈ C, (G.mult R p S : ℝ) *
        ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T)
      (fun R hR => mul_nonneg (hperron R hR).1.le (hmid R)) hR₀
  by_contra hneg
  have hc1 : ∀ R ∈ C, ∀ p : G.Production R, ∑ S ∈ C, G.mult R p S ≤ 1 := by
    intro R hR p
    by_contra h
    exact hneg (key ⟨R, hR, p, by omega⟩)
  -- the row sums of the block are `≤ 1`, and `ℓ` forces them to be `1`
  have hrow : ∀ R, ∑ S ∈ C, G.meanMatrix Q R S =
      ∑ p : G.Production R, Q R p * ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ) := by
    intro R
    simp only [G.meanMatrix_apply, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdef : ∀ R ∈ C, 0 ≤ ∑ p : G.Production R, Q R p *
      (1 - ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ)) := fun R hR =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hQ R p).le (by
      have : ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc1 R hR p
      linarith)
  have hsum1 : ∀ R, ∑ p : G.Production R, Q R p * (1 - ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ)) =
      1 - ∑ S ∈ C, G.meanMatrix Q R S := fun R => by
    rw [hrow]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hQp.2 R]
  have hzero : ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p *
      (1 - ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ)) = 0 := by
    rw [Finset.sum_congr rfl fun R _ => by rw [hsum1 R]]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have : ∑ R ∈ C, ℓ R = ∑ R ∈ C, ∑ S ∈ C, ℓ S * G.meanMatrix Q S R :=
      Finset.sum_congr rfl fun R hR => ((hperron R hR).2.2.1).symm
    rw [this, Finset.sum_comm]
    simp only [Finset.mul_sum]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun R hR =>
    mul_nonneg (hperron R hR).1.le (hdef R hR)).1 hzero
  have hone : ∀ R ∈ C, ∀ p : G.Production R, 1 ≤ ∑ S ∈ C, G.mult R p S := by
    intro R hR p
    have h1 := hall R hR
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (hperron R hR).1.ne'
    · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (hQ R p).le (by
        have : ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc1 R hR p
        linarith)).1 h p (Finset.mem_univ p)
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (hQ R p).ne'
      · have : ((∑ S ∈ C, G.mult R p S : ℕ) : ℝ) = 1 := by linarith
        exact_mod_cast this.ge
  -- every production at a rule of `C` keeps a rule of `C`, so no rule of `C` is productive
  have hnone : ∀ R, G.IsProductive R → R ∉ C := by
    intro R hR
    induction hR with
    | @step R p h ih =>
      intro hRC
      obtain ⟨S, hS, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ S ∈ C, G.mult R p S ≠ 0 by have := hone R hRC p; omega)
      exact ih S hm hS
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC.1
  exact hnone R₀ (hprod R₀) hR₀

/-- **The expected charge at a rule reaching no critical component converges** to that of `Q` as `x
↑ 1`. Here `G` is admissible from `s` at the charge `γ` and `Q` is proper and strictly positive with
a mean matrix of spectral radius one. -/
theorem tendsto_expectedCharge_sizeTiltRows_of_not_reachesCritical {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) {S : V}
    (hS : ¬ G.ReachesCritical Q S) :
    Tendsto (fun x => G.expectedCharge γ (G.sizeTiltRows Q x) S) (𝓝[<] 1)
      (𝓝 (G.expectedCharge γ Q S)) := by
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le
  refine tendsto_expectedCharge_of_componentRadius_lt_one hadm.charge_pos
    (fun T _ q => hQ T q) (fun T hT => ?_)
    (fun T _ q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim T) q)
  have hreach : Relation.ReflTransGen (Condensation.Refs G) S T := by
    rcases (Condensation.mem_downClosure _ _ _).1 hT with h | h
    · exact h ▸ Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  rcases componentRadius_lt_one_or_isCriticalComponent (fun R p => (hQ R p).le) hcrit.le T with
    h | h
  · exact h
  · exact absurd ⟨_, h, T, (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl), hreach⟩ hS

/-- **The square-root amplitude of the expected charge on a critical component.** With no critical
component above another, at a rule `S` of a critical component `C`, `√(1 − x)·Γ_x(S) →
½·a_C·c̄_C·v(S)` as `x ↑ 1`. Here `G` is admissible from `s` at the charge `γ`, `Q` is proper and
strictly positive with a mean matrix of spectral radius one, and `ℓ` and `v` are strictly positive
left and right Perron vectors of `C`. -/
theorem tendsto_sqrt_mul_expectedCharge_of_isCriticalComponent {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    {ℓ v : V → ℝ} {C : Finset V} (hC : IsCriticalComponent G Q C)
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    {S : V} (hS : S ∈ C) :
    Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S) (𝓝[<] 1)
      (𝓝 ((1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v S)) := by
  have hprod := hadm.productive
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hnn : ∀ R ∈ C, 0 ≤ G.outsideCharge G.unitCharge Q C R := fun R _ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 R p) (add_nonneg zero_le_one
      (Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _)
        (ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hQ0 T)))
  have hd1 : 0 < ∑ R ∈ C, ℓ R * G.outsideCharge G.unitCharge Q C R := by
    refine Finset.sum_pos' (fun R hR => mul_nonneg (hperron R hR).1.le (hnn R hR))
      ⟨S, hS, mul_pos (hperron S hS).1 ?_⟩
    obtain ⟨p⟩ := G.nonempty S
    exact Finset.sum_pos' (fun q _ => mul_nonneg (hQ0 S q) (add_nonneg zero_le_one
      (Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _)
        (ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hQ0 T))))
      ⟨p, Finset.mem_univ _, mul_pos (hQ S p) (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _)
          (ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hQ0 T)))⟩
  have hH := secondMoment_pos_of_isCriticalComponent hprod hQp hQ hC hperron
  have ha : 0 < G.amplitude Q C ℓ v := Real.sqrt_pos.2 (by positivity)
  have ha2 : G.amplitude Q C ℓ v ^ 2 * G.secondMoment Q C ℓ v =
      2 * ∑ R ∈ C, ℓ R * G.outsideCharge G.unitCharge Q C R := by
    rw [amplitude, Real.sq_sqrt (by positivity)]
    field_simp
  -- a rule outside `C` met from `C` reaches no critical component
  have hbelow : ∀ R ∈ C, ∀ p : G.Production R, ∀ T ∉ C, G.mult R p T ≠ 0 →
      ¬ G.ReachesCritical Q T := by
    rintro R hR p T hTC hc ⟨C', hC', T', hT', hreach⟩
    by_cases hCC : C = C'
    · subst hCC
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with h | h
      · exact hTC (h ▸ hT')
      · apply hTC
        rw [← hC.component_eq hR, Condensation.mem_component_iff]
        refine Or.inr ⟨Relation.TransGen.single ⟨p, hc⟩, ?_⟩
        have hT'R := (Condensation.mem_component_iff _ _ _).1 (hC.component_eq hR ▸ hT')
        rcases hT'R with h' | h'
        · exact h' ▸ h
        · exact h.trans h'.2
    · exact hgen C C' hC hC' hCC
        ⟨R, hR, T', hT', Relation.ReflTransGen.head ⟨p, hc⟩ hreach⟩
  have key := tendsto_sqrt_mul_expectedCharge_of_amplitude hadm hQp hQ hcrit hC hperron ha hH
    (fun T hT => tendsto_one_sub_sizeTransform_div_sqrt_of_isCriticalComponent hprod hQp hQ
      hcrit hgen hC hperron ha ha2 hT)
    (fun R hR p T hT hc => ⟨tendsto_one_sub_sizeTransform_div_sqrt_of_not_reachesCritical hprod
      hQp hQ hcrit (hbelow R hR p T hT hc),
      tendsto_expectedCharge_sizeTiltRows_of_not_reachesCritical hadm hQp hQ hcrit
        (hbelow R hR p T hT hc)⟩) hS
  have hval : (∑ R ∈ C, ℓ R * G.outsideCharge γ Q C R) /
      (G.amplitude Q C ℓ v * G.secondMoment Q C ℓ v) * v S =
      (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v S := by
    have e : G.amplitude Q C ℓ v * G.secondMoment Q C ℓ v =
        2 * (∑ R ∈ C, ℓ R * G.outsideCharge G.unitCharge Q C R) / G.amplitude Q C ℓ v := by
      rw [eq_div_iff ha.ne', ← ha2]
      ring
    rw [e, meanChargePerNode]
    field_simp
  rw [← hval]
  exact key

/-- **Stability of a perturbed resolvent system.** If `A_i → A₀` with `1 − A₀` invertible,
`(1 − A_i) u_i = r_i` eventually and `r_i → 0`, then `u_i → 0`. -/
theorem tendsto_zero_of_one_sub_mulVec {ι : Type*} {l : Filter ι} {A : ι → Matrix V V ℝ}
    {A₀ : Matrix V V ℝ} (hunit : IsUnit ((1 : Matrix V V ℝ) - A₀))
    (hA : Tendsto A l (𝓝 A₀)) {u r : ι → V → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, ((1 : Matrix V V ℝ) - A i) *ᵥ u i = r i) : Tendsto u l (𝓝 0) := by
  have hinv := Matrix.tendsto_inv_one_sub hunit hA
  have hdet0 : ((1 : Matrix V V ℝ) - A₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hdc : Continuous fun B : Matrix V V ℝ => ((1 : Matrix V V ℝ) - B).det :=
    (continuous_const.sub continuous_id).matrix_det
  have hdet : Tendsto (fun i => ((1 : Matrix V V ℝ) - A i).det) l
      (𝓝 ((1 : Matrix V V ℝ) - A₀).det) :=
    (hdc.tendsto _).comp hA
  have hne := hdet.eventually_ne hdet0
  have hmv : Continuous fun p : Matrix V V ℝ × (V → ℝ) => p.1 *ᵥ p.2 := by
    fun_prop
  have hpair : Tendsto (fun i => (((1 : Matrix V V ℝ) - A i)⁻¹, r i)) l
      (𝓝 (((1 : Matrix V V ℝ) - A₀)⁻¹, (0 : V → ℝ))) := hinv.prodMk_nhds hr
  have hlim : Tendsto (fun i => ((1 : Matrix V V ℝ) - A i)⁻¹ *ᵥ r i) l
      (𝓝 (((1 : Matrix V V ℝ) - A₀)⁻¹ *ᵥ 0)) :=
    (hmv.tendsto _).comp hpair
  rw [Matrix.mulVec_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [h, hne] with i hi hd
  rw [← hi, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- **The solved-charge amplitudes propagate to the middle rules.** If `√(1 − x)·Γ_x(S) → β(S)` at
every rule that lies in a critical component or reaches none, then the same holds at every rule that
reaches a critical component without lying in one, for `β` solving the linear system there. Here `G`
is admissible from `s` at the charge `γ` and `Q` is proper and strictly positive with a mean matrix
of spectral radius one. -/
theorem tendsto_sqrt_mul_expectedCharge_of_middle {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) (β : V → ℝ)
    (hβlin : ∀ R, G.ReachesCritical Q R → (¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) →
      β R = ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * β S)
    (hout : ∀ S, (¬ G.ReachesCritical Q S ∨ ∃ C, IsCriticalComponent G Q C ∧ S ∈ C) →
      Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S)
        (𝓝[<] 1) (𝓝 (β S)))
    {R : V} (hR : G.ReachesCritical Q R) (hnot : ¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) :
    Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) R) (𝓝[<] 1)
      (𝓝 (β R)) := by
  classical
  have : Nonempty V := ⟨R⟩
  set N : Finset V := G.middleSet Q with hNdef
  set P : ℝ → G.ProdFun := G.sizeTiltRows Q with hPdef
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le
  have hs0 : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hMt : Tendsto (fun x => G.meanMatrix (P x)) (𝓝[<] 1) (𝓝 (G.meanMatrix Q)) :=
    ((continuous_meanMatrix (G := G)).tendsto Q).comp hlim
  have hMe : ∀ R S, Tendsto (fun x => G.meanMatrix (P x) R S) (𝓝[<] 1)
      (𝓝 (G.meanMatrix Q R S)) := fun R S =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hMt R) S
  have hAt : Tendsto (fun x => (G.meanMatrix (P x)).blockOn (↑N : Set V)) (𝓝[<] 1)
      (𝓝 ((G.meanMatrix Q).blockOn (↑N : Set V))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    by_cases h : i ∈ (↑N : Set V) ∧ j ∈ (↑N : Set V)
    · simp only [Matrix.blockOn, Matrix.of_apply, if_pos h]
      exact hMe i j
    · simp only [Matrix.blockOn, Matrix.of_apply, if_neg h]
      exact tendsto_const_nhds
  have hcp : ∀ R, Tendsto (fun x => G.chargePerNode γ (P x) R) (𝓝[<] 1)
      (𝓝 (G.chargePerNode γ Q R)) := fun R => by
    simp only [chargePerNode_apply]
    exact tendsto_finsetSum _ fun p _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R) p).mul_const _
  have hunit : IsUnit ((1 : Matrix V V ℝ) - (G.meanMatrix Q).blockOn (↑N : Set V)) :=
    Matrix.isUnit_one_sub_of_realRadius_lt_one ((Matrix.realRadius_lt_one_iff _).2
      (spectralRadius_blockOn_middleSet_lt_one (fun R p => (hQ R p).le) hcrit.le))
  have hsafe : ∀ᶠ x in 𝓝[<] (1 : ℝ), G.IsSubcriticalLaw (P x) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact (sizeTiltRows_safe_of_realRadius_le_one hadm.productive hQp hQ hcrit.le hx.1 hx.2).2.2
  set z : ℝ → V → ℝ := fun x S => Real.sqrt (1 - x) * G.expectedCharge γ (P x) S with hz
  have hzeq : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ R, z x R = Real.sqrt (1 - x) * G.chargePerNode γ (P x) R +
      ∑ S, G.meanMatrix (P x) R S * z x S := by
    filter_upwards [hsafe] with x hx R
    have h := congrFun (ChargedChartBijection.expectedCharge_eq_affine hx γ) R
    rw [Pi.add_apply, Matrix.mulVec, dotProduct] at h
    simp only [hz]
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  -- the outside rules
  have hoS : ∀ S ∉ N, Tendsto (z · S) (𝓝[<] 1) (𝓝 (β S)) := fun S hS => by
    refine hout S ?_
    by_contra hcon
    push Not at hcon
    exact hS (mem_middleSet.2 ⟨hcon.1, fun h => hcon.2 h.choose h.choose_spec.1 h.choose_spec.2⟩)
  set zo : ℝ → V → ℝ := fun x S => if S ∈ N then 0 else z x S with hzo
  set bn : V → ℝ := fun S => if S ∈ N then β S else 0 with hbn
  set bo : V → ℝ := fun S => if S ∈ N then 0 else β S with hbo
  have hzoT : ∀ S, Tendsto (fun x => zo x S) (𝓝[<] 1) (𝓝 (bo S)) := fun S => by
    by_cases h : S ∈ N
    · simp only [hzo, hbo, if_pos h]; exact tendsto_const_nhds
    · simp only [hzo, hbo, if_neg h]; exact hoS S h
  set u : ℝ → V → ℝ := fun x R => if R ∈ N then z x R - β R else 0 with hu
  set r : ℝ → V → ℝ := fun x R => if R ∈ N then Real.sqrt (1 - x) * G.chargePerNode γ (P x) R +
    (G.meanMatrix (P x) *ᵥ zo x) R + (G.meanMatrix (P x) *ᵥ bn) R - β R else 0 with hr
  have hsplit : ∀ (M : Matrix V V ℝ) (R : V) (f : V → ℝ),
      ∑ S, M R S * f S = ∑ S ∈ N, M R S * f S + ∑ S, M R S * (if S ∈ N then 0 else f S) := by
    intro M R f
    have : ∀ S, M R S * f S = (if S ∈ N then M R S * f S else 0) +
        M R S * (if S ∈ N then 0 else f S) := fun S => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun S _ => this S, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hsplit2 : ∀ (M : Matrix V V ℝ) (R : V),
      (M *ᵥ bn) R = ∑ S ∈ N, M R S * β S := by
    intro M R
    simp only [Matrix.mulVec, dotProduct, hbn, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsys : ∀ᶠ x in 𝓝[<] (1 : ℝ), ((1 : Matrix V V ℝ) -
      (G.meanMatrix (P x)).blockOn (↑N : Set V)) *ᵥ u x = r x := by
    filter_upwards [hzeq] with x hx
    funext R
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    by_cases hR : R ∈ N
    · rw [Matrix.blockOn_mulVec_apply_of_mem _ N _ hR]
      simp only [hu, hr, if_pos hR]
      have hN : ∑ S ∈ N, G.meanMatrix (P x) R S * (if S ∈ N then z x S - β S else 0) =
          ∑ S ∈ N, G.meanMatrix (P x) R S * (z x S - β S) :=
        Finset.sum_congr rfl fun S hS => by rw [if_pos hS]
      rw [hN, hx R, hsplit (G.meanMatrix (P x)) R (z x), hsplit2]
      simp only [hzo, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      ring
    · simp only [hu, hr, if_neg hR]
      rw [Matrix.mulVec, dotProduct]
      simp [Matrix.blockOn_of_notMem_left (fun h => hR (Finset.mem_coe.1 h))]
  have hrT : Tendsto r (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun R => ?_
    by_cases hR : R ∈ N
    · simp only [hr, if_pos hR]
      have h1 : Tendsto (fun x => (G.meanMatrix (P x) *ᵥ zo x) R) (𝓝[<] 1)
          (𝓝 ((G.meanMatrix Q *ᵥ bo) R)) := by
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finsetSum _ fun S _ => (hMe R S).mul (hzoT S)
      have h2 : Tendsto (fun x => (G.meanMatrix (P x) *ᵥ bn) R) (𝓝[<] 1)
          (𝓝 ((G.meanMatrix Q *ᵥ bn) R)) := by
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finsetSum _ fun S _ => (hMe R S).mul_const _
      have h3 := ((hs0.mul (hcp R)).add h1).add h2 |>.sub_const (β R)
      have hv : (0 : ℝ) * G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ bo) R +
          (G.meanMatrix Q *ᵥ bn) R - β R = 0 := by
        have hRm : R ∈ G.middleSet Q := hR
        have hm := mem_middleSet.1 hRm
        have := hβlin R hm.1 hm.2
        rw [← Skeleton.mulVec_meanMatrix_apply] at this
        have hsum : (G.meanMatrix Q *ᵥ β) R = (G.meanMatrix Q *ᵥ bo) R +
            (G.meanMatrix Q *ᵥ bn) R := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [hbo, hbn]
          split_ifs <;> ring
        rw [zero_mul, zero_add, ← hsum, ← this]
        ring
      rw [hv] at h3
      exact h3
    · simp only [hr, if_neg hR]
      exact tendsto_const_nhds
  have huT := tendsto_zero_of_one_sub_mulVec hunit hAt hrT hsys
  have hRN : R ∈ N := mem_middleSet.2 ⟨hR, hnot⟩
  have := (tendsto_pi_nhds.1 huT R).add_const (β R)
  simp only [hu, if_pos hRN, Pi.zero_apply, zero_add] at this
  refine this.congr fun x => ?_
  simp only [hz]
  ring

/-- **Every expected charge, scaled by `√(1 − x)`, converges to its solved-charge amplitude.** Here
`G` is admissible from `s` at the charge `γ`, `Q` is proper and strictly positive with a mean matrix
of radius one, no critical component of it reaches another, `ℓ` and `v` are strictly positive left
and right Perron vectors on each critical component, and `β` is the amplitude they give. -/
theorem tendsto_sqrt_mul_expectedCharge_sizeTiltRows {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (ℓ v β : V → ℝ)
    (hperron : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    (hβC : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C,
      β R = (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v R)
    (hβ0 : ∀ R, ¬ G.ReachesCritical Q R → β R = 0)
    (hβlin : ∀ R, G.ReachesCritical Q R → (¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) →
      β R = ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * β S) (S : V) :
    Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S) (𝓝[<] 1)
      (𝓝 (β S)) := by
  have hs0 : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hout : ∀ S, (¬ G.ReachesCritical Q S ∨ ∃ C, IsCriticalComponent G Q C ∧ S ∈ C) →
      Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S)
        (𝓝[<] 1) (𝓝 (β S)) := by
    rintro S (hS | ⟨C, hC, hSC⟩)
    · rw [hβ0 S hS]
      simpa using hs0.mul
        (tendsto_expectedCharge_sizeTiltRows_of_not_reachesCritical hadm hQp hQ hcrit hS)
    · rw [hβC C hC S hSC]
      exact tendsto_sqrt_mul_expectedCharge_of_isCriticalComponent hadm hQp hQ hcrit hgen hC
        (hperron C hC) hSC
  by_cases hS : ¬ G.ReachesCritical Q S ∨ ∃ C, IsCriticalComponent G Q C ∧ S ∈ C
  · exact hout S hS
  · push Not at hS
    exact tendsto_sqrt_mul_expectedCharge_of_middle hadm hQp hQ hcrit β hβlin hout hS.1
      (by push Not; exact hS.2)

/-- **The solved-charge amplitude of a critical component is positive**: `½·a_C·c̄_C > 0`. Here `G`
is productive, `γ` a positive charge, `Q` proper and strictly positive, and `ℓ` and `v` are positive
on `C` and fixed by the block of the mean matrix on `C`, on the left and on the right. -/
theorem amplitude_mul_meanChargePerNode_pos (hprod : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : IsCriticalComponent G Q C) {ℓ v : V → ℝ}
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    {T : V} (hT : T ∈ C) :
    0 < (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hout : ∀ (γ' : G.ProdFun), G.IsPositiveCharge γ' →
      0 < ∑ R ∈ C, ℓ R * G.outsideCharge γ' Q C R := by
    intro γ' hγ'
    refine Finset.sum_pos' (fun R hR => mul_nonneg (hperron R hR).1.le ?_) ⟨T, hT, ?_⟩
    · exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 R p) (add_nonneg (hγ' R p).le
        (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
          (ChargedChartBijection.expectedCharge_nonneg hγ' hQ0 S)))
    · refine mul_pos (hperron T hT).1 ?_
      obtain ⟨p⟩ := G.nonempty T
      refine Finset.sum_pos' (fun q _ => mul_nonneg (hQ0 T q) (add_nonneg (hγ' T q).le
        (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
          (ChargedChartBijection.expectedCharge_nonneg hγ' hQ0 S)))) ⟨p, Finset.mem_univ _,
          mul_pos (hQ T p)
          (add_pos_of_pos_of_nonneg (hγ' T p) (Finset.sum_nonneg fun S _ => mul_nonneg
            (Nat.cast_nonneg _) (ChargedChartBijection.expectedCharge_nonneg hγ' hQ0 S)))⟩
  have h1 := hout G.unitCharge (fun _ _ => one_pos)
  have hH := secondMoment_pos_of_isCriticalComponent hprod hQp hQ hC hperron
  have ha : 0 < G.amplitude Q C ℓ v := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < G.meanChargePerNode γ Q C ℓ := div_pos (hout γ hγ) h1
  positivity

/-- **The solved-charge amplitudes are positive exactly where a critical component is reached**:
`β(R) > 0` at every rule reaching a critical component. Here `G` is admissible from `s` at the
charge `γ`, `Q` is proper and strictly positive with a mean matrix of spectral radius one, and no
critical component lies above another. The vector `β` equals `½·a_C·c̄_C·v` on each critical
component `C`, built from its positive Perron vectors `ℓ` and `v`, is zero at rules reaching no
critical component and satisfies `β = M_Q β` at the other rules. -/
theorem beta_pos_of_reachesCritical {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (ℓ v β : V → ℝ)
    (hperron : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    (hβC : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C,
      β R = (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v R)
    (hβ0 : ∀ R, ¬ G.ReachesCritical Q R → β R = 0)
    (hβlin : ∀ R, G.ReachesCritical Q R → (¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) →
      β R = ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * β S)
    {R : V} (hR : G.ReachesCritical Q R) :
    0 < β R := by
  have hβnn : ∀ S, 0 ≤ β S := fun S => by
    refine ge_of_tendsto (tendsto_sqrt_mul_expectedCharge_sizeTiltRows hadm hQp hQ hcrit hgen
      ℓ v β hperron hβC hβ0 hβlin S) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact mul_nonneg (Real.sqrt_nonneg _) (ChargedChartBijection.expectedCharge_nonneg
      hadm.charge_pos (fun T q => sizeTiltRows_nonneg (fun T q => (hQ T q).le) hx.1.le T q) S)
  have hcritpos : ∀ C, IsCriticalComponent G Q C → ∀ S ∈ C, 0 < β S := fun C hC S hS => by
    rw [hβC C hC S hS]
    exact mul_pos (amplitude_mul_meanChargePerNode_pos hadm.productive hadm.charge_pos hQp hQ hC
      (hperron C hC) hS) (hperron C hC S hS).2.1
  obtain ⟨C, hC, T, hT, hRT⟩ := hR
  induction hRT using Relation.ReflTransGen.head_induction_on with
  | refl => exact hcritpos C hC T hT
  | head hab hbc ih =>
    rename_i a b
    by_cases hin : ∃ C', IsCriticalComponent G Q C' ∧ a ∈ C'
    · obtain ⟨C', hC', ha⟩ := hin
      exact hcritpos C' hC' a ha
    · rw [hβlin a ⟨C, hC, T, hT, Relation.ReflTransGen.head hab hbc⟩ hin]
      obtain ⟨q, hq⟩ := hab
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun p : G.Production a =>
        Q a p * ∑ S, (G.mult a p S : ℝ) * β S) (fun p _ => mul_nonneg (hQ a p).le
          (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hβnn S)))
          (Finset.mem_univ q))
      refine mul_pos (hQ a q) (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun S => (G.mult a q S : ℝ) * β S) (fun S _ => mul_nonneg (Nat.cast_nonneg _)
          (hβnn S)) (Finset.mem_univ b)))
      exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)) ih

/-- **The generic value of the tilt limit.** At a critical proper strictly positive law on an
admissible grammar in which no critical component reaches another, at a rule `R` reaching a critical
component, the read-off shares of the size tilts converge as `x ↑ 1` to
`n_R·Q(p|R)·Σ_S c_p(S)β_S/β_R`. Here `ℓ`, `v` are strictly positive left and right Perron vectors on
every critical component and `β` is the solved-charge amplitude they give
(`IsTiltSolvedChargeAmplitude`). -/
theorem tendsto_chartInv_sizeTiltRows_generic_value {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (ℓ v β : V → ℝ)
    (hperron : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    (hβC : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C,
      β R = (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v R)
    (hβ0 : ∀ R, ¬ G.ReachesCritical Q R → β R = 0)
    (hβlin : ∀ R, G.ReachesCritical Q R → (¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) →
      β R = ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * β S)
    {R : V} (hR : G.ReachesCritical Q R) (p : G.Production R) :
    Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
      (𝓝 ((G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * β S) / β R)) := by
  have hlim := tendsto_sqrt_mul_expectedCharge_sizeTiltRows hadm hQp hQ hcrit hgen ℓ v β
    hperron hβC hβ0 hβlin
  have hβR := beta_pos_of_reachesCritical hadm hQp hQ hcrit hgen ℓ v β hperron hβC hβ0 hβlin hR
  have hQx : Tendsto (fun x => G.sizeTiltRows Q x R p) (𝓝[<] 1) (𝓝 (Q R p)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      (tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le) R) p
  have hs0 : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hnum : Tendsto (fun x => Real.sqrt (1 - x) * γ R p + ∑ S, (G.mult R p S : ℝ) *
      (Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S)) (𝓝[<] 1)
      (𝓝 (0 * γ R p + ∑ S, (G.mult R p S : ℝ) * β S)) :=
    (hs0.mul_const _).add (tendsto_finsetSum _ fun S _ => (hlim S).const_mul _)
  have h := ((tendsto_const_nhds (x := (G.n R : ℝ))).mul hQx).mul hnum |>.div (hlim R) hβR.ne'
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hsx : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.2 (by simp only [Set.mem_Iio] at hx; linarith)
  simp only [Pi.div_apply]
  rw [chartInv_apply, prodChargeAtExpected_apply]
  have : Real.sqrt (1 - x) * γ R p + ∑ S, (G.mult R p S : ℝ) *
      (Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S) =
      Real.sqrt (1 - x) * (γ R p + ∑ S, (G.mult R p S : ℝ) *
        G.expectedCharge γ (G.sizeTiltRows Q x) S) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [this, mul_left_comm, mul_div_mul_left _ _ hsx.ne']

/-- **The clause at a rule reaching no critical component**: the read-off of the size tilts
converges to the read-off of `Q` itself. Here `G` is admissible from `s` at the charge `γ` and `Q`
is proper and strictly positive with a mean matrix of spectral radius one. -/
theorem tendsto_chartInv_sizeTiltRows_no_critical {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) {R : V}
    (hR : ¬ G.ReachesCritical Q R) (p : G.Production R) :
    Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
      (𝓝 (G.chartInv γ Q R p)) := by
  have h := (cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical hadm false hQp hQ hcrit
    (R := R) (fun C hC ⟨T, hT, hRT⟩ => hR ⟨C, hC, T, hT, ?_⟩)).2 p
  · simpa [cutIf_false] using h
  · simpa [cutIf_false] using hRT

end Skeleton

end PricedGrammars

end
