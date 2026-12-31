/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.StructureChange.KeptPresentation
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.SolvedChargeAlgebraic
import PricedGrammars.StructureChange.ProductiveRestrictionAdmissible

/-!
# The solve at a closed share vector and the productive part of its support

On a finite skeleton, at a positive charge and a closed share vector `m` (nonnegative,
summing to the production count at every rule, zeros allowed), the support grammar of `m` keeps the
productions of positive share. Nothing is assumed about it: some of its rules may be not
productive. This module shows that the iterates of the pricing operator from zero converge exactly
at the rules productive in the support grammar and tend to infinity at the others, and that at a
productive rule the limit is the solve of an admissible grammar with positive shares: the support
grammar restricted to its productive part at the rule (its productions whose references are all
productive, on the rules they reach from it), with the shares rescaled to its production count.
A production with a reference that is not productive drops out of the harmonic mean in the limit,
because its production charge grows without bound. In particular, at data in a ring every solve
that is finite is algebraic over it.

## Main definitions

* `Skeleton.productiveSupport m R hR`, `Skeleton.productiveSupportStart m R hR` — the restriction
  along the support of `m` (a plain family: no kept set is asked) at a rule `R` that derives within
  it (`hR`), and `R` as its start.
* `Skeleton.productiveSupportCharge γ m R hR`, `Skeleton.productiveSupportShares m R hR` — the
  charge read on it, and the shares of `m` rescaled by `k_T/n_T`.

## Main results

* `Skeleton.chargedLfp_eq_productionCountKeptChargedLfp_productiveMask` — at a positive charge and a
  share vector (all shares positive), the from-zero solve at a productive rule equals the from-zero
  solve of the restriction to the productive part at the inherited charge and the rescaled shares;
  the statement gives it as the production-count-kept solve along the productive mask, which is that
  solve (`Skeleton.restrictToProductive_chargedLfp`).
* `Skeleton.bddAbove_iterate_zero_iff_isProductive` — at a positive charge and a closed share
  vector on a skeleton, the iterates from zero are bounded above at a rule exactly
  when the rule is productive in the support grammar;
  `Skeleton.tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive` — they tend to
  infinity at every other rule (the least fixed point is infinite there).
* `Skeleton.chargedLfp_eq_productiveSupport_chargedLfp` — same hypotheses: at a rule productive in
  the support grammar, the from-zero solve equals that of `Skeleton.productiveSupport` at `R` at
  `Skeleton.productiveSupportCharge` and `Skeleton.productiveSupportShares` (taking the proof
  that `R` derives within the support, read through the mask's presentation), a skeleton
  that is productive and preconditioned
  (`Skeleton.restrictToKept_isPreconditioned_productive`), with positive shares.
* `Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range` — at a positive
  charge and a closed share vector, both with values in the image of a commutative ring `K`, with no
  hypothesis on the support grammar, the from-zero solve at every rule productive in the support
  grammar is algebraic over `K`;
  `Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_rat` is the case `K = ℚ`.

## Modeling decisions

* The solve is the library's real-valued from-zero solve `Skeleton.chargedLfp`, the supremum of the
  iterates from zero; at a rule where the iterates are unbounded it carries the junk value `0`. What
  this module proves there is the divergence of the iterates; the algebraic statement is made only
  at the rules productive in the support grammar, where the solve is finite.
* The support grammar is `G.maskSub (G.supportOf m hA)`, formed only when the support of `m` is
  a kept set (`hA`; at a closed share vector `hm` it is `hm.support`), and its shares are the
  face's own `Skeleton.faceMult m hA`, at which its operator is the operator of `G` at `m`
  (`Skeleton.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult`). The reduction on a
  single skeleton reads the production-count-kept operator along `Skeleton.productiveMask` (a
  plain family: no masked grammar is formed along it); the restriction to the productive part at
  `R` (`Skeleton.restrictToProductive`) carries it at the rules it reaches from `R`, where its
  operator at the rescaled shares is that production-count-kept operator, whose numerator is the
  full production count; on a skeleton, the rules that derive and the productive rules
  are the same.
* The productive part of the support is the restriction along the support of `m`
  (`Skeleton.restrictToKept`), a plain family whatever `m` is: it is formed exactly when the rule
  derives within the support, with no kept set asked. At a closed share vector the solve reaches
  it from the support grammar's productive part, to which it is isomorphic start to start
  (`Skeleton.KeptPresentation.restrictIso`); the solves agree across that isomorphism.
* Data in a ring `K` are real families with values in the image of `algebraMap K ℝ`, the
  convention of `Skeleton.isAlgebraic_chargedLfp_of_mem_range`, which the algebraic statement
  applies to the productive part of the support grammar over the fraction field of `K` (the
  rescaled shares divide by production counts); rational data are the values `∃ q : ℚ, γ R p = q`.
  Where `algebraMap K ℝ` is not injective every real number is algebraic over `K`.

## Scope

* The charge is positive at every production; this is not dropped here. The reduction on a
  single skeleton is stated at share vectors (positive and normalised); closed share vectors
  enter through their support grammar.
* At a rule that is not productive in the support grammar no finite value is assigned: only the
  divergence of the iterates is proved here.
* The pricing output's probabilities and the expected charge at such a closed share vector are
  not treated in this module.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

section Restriction

variable {F : Skeleton V} {s : V} (hs : F.IsProductive s)

/-- The operator of the restriction to the productive part at a productive start `s`, at a
charge `γ` of `F` read on it, the shares `m` of `F` read on it and rescaled by `k_T/n_T` (`k_T` the
number of productions of `T` whose references all derive, `n_T` its number of productions), and a
restricted state, is the production-count-kept operator of `F` along those productions at every
rule of the restriction. -/
private theorem restrictToProductive_chargedPhiAtShares (γ m : F.ProdFun) (x : V → ℝ)
    (T : {R : V // R ∈ F.productiveReachSet s hs}) :
    (F.restrictToProductive s hs).chargedPhiAtShares (F.restrictToProductiveProdFun s hs γ)
        (F.restrictToProductiveProdFun s hs fun R p =>
          (F.maskDeg F.productiveMask R : ℝ) / (F.n R : ℝ) * m R p) (fun T => x (T : V)) T =
      F.productionCountKeptPhi γ m F.productiveMask x T.1 := by
  classical
  have hmean : ∀ p : (F.restrictToProductive s hs).Production T,
      (F.restrictToProductive s hs).prodCharge (F.restrictToProductiveProdFun s hs γ)
          (fun T => x (T : V)) p = F.prodCharge γ x p.1 := by
    intro p
    simp only [prodCharge, restrictToProductive_mult, restrictToProductiveProdFun_apply]
    congr 1
    rw [← Finset.sum_subtype (F.productiveReachSet s hs) (fun _ => Iff.rfl)
      (fun S => (F.mult T.1 p.1 S : ℝ) * x S)]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hm : F.mult T.1 p.1 S = 0 := by
      by_contra hm
      exact hS ((F.mem_productiveReachSet hs).2
        (((F.mem_productiveReachSet hs).1 T.2).step p.1 p.2 hm))
    simp [hm]
  have hk : (F.restrictToProductive s hs).n T = F.maskDeg F.productiveMask T.1 :=
    Fintype.card_coe _
  have hk0 : F.maskDeg F.productiveMask T.1 ≠ 0 := by
    have := F.restrictToProductive_prod_nonempty s hs T
    rw [← hk]
    exact Fintype.card_ne_zero
  have hn0 : F.n T.1 ≠ 0 := fun h =>
    hk0 (Nat.eq_zero_of_le_zero (h ▸ F.maskDeg_le_n F.productiveMask T.1))
  have hsum : ∑ p : (F.restrictToProductive s hs).Production T,
      F.restrictToProductiveProdFun s hs (fun R p =>
          (F.maskDeg F.productiveMask R : ℝ) / (F.n R : ℝ) * m R p) T p *
        ((F.restrictToProductive s hs).prodCharge (F.restrictToProductiveProdFun s hs γ)
          (fun T => x (T : V)) p)⁻¹ =
      (F.maskDeg F.productiveMask T.1 : ℝ) / (F.n T.1 : ℝ) *
        ∑ p ∈ F.productiveMask T.1, m T.1 p * (F.prodCharge γ x p)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (F.productiveMask T.1)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [hmean, restrictToProductiveProdFun_apply, mul_assoc]
  unfold chargedPhiAtShares productionCountKeptPhi
  rw [hsum, hk]
  rcases eq_or_ne (∑ p ∈ F.productiveMask T.1, m T.1 p * (F.prodCharge γ x p)⁻¹) 0 with h0 | h0
  · rw [h0, mul_zero, div_zero, div_zero]
  · have hnR : (F.n T.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have hkR : (F.maskDeg F.productiveMask T.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
    field_simp

/-- The from-zero solve of the restriction to the productive part at a productive start `s`, at
a charge of `F` read on it and the shares of `F` read on it rescaled as in
`restrictToProductive_chargedPhiAtShares`, is the production-count-kept from-zero solve of `F`
along the productions whose references all derive, at every rule of the restriction. -/
private theorem restrictToProductive_chargedLfp (γ m : F.ProdFun)
    (T : {R : V // R ∈ F.productiveReachSet s hs}) :
    (F.restrictToProductive s hs).chargedLfp (F.restrictToProductiveProdFun s hs γ)
        (F.restrictToProductiveProdFun s hs fun R p =>
          (F.maskDeg F.productiveMask R : ℝ) / (F.n R : ℝ) * m R p) T =
      F.productionCountKeptChargedLfp γ m F.productiveMask T.1 := by
  have hit : ∀ k, ((F.restrictToProductive s hs).chargedPhiAtShares
      (F.restrictToProductiveProdFun s hs γ) (F.restrictToProductiveProdFun s hs fun R p =>
          (F.maskDeg F.productiveMask R : ℝ) / (F.n R : ℝ) * m R p))^[k] 0 =
        fun T : {R : V // R ∈ F.productiveReachSet s hs} =>
          ((F.productionCountKeptPhi γ m F.productiveMask)^[k] 0) (T : V) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext T
      exact restrictToProductive_chargedPhiAtShares hs γ m _ T
  rw [chargedLfp_apply, productionCountKeptChargedLfp_apply]
  exact iSup_congr fun k => congrFun (hit k) T

end Restriction

section Core

variable {H : Skeleton V} {γ m : H.ProdFun}

/-- A productive rule has a production all of whose references are productive. -/
theorem exists_mem_productiveMask_of_isProductive {R : V} (hR : H.IsProductive R) :
    ∃ p, p ∈ H.productiveMask R := by
  cases hR with
  | step p h => exact ⟨p, H.mem_productiveMask.2 h⟩

/-- A rule with a production in the productive mask is productive. -/
theorem isProductive_of_mem_productiveMask {R : V} {p : H.Production R}
    (hp : p ∈ H.productiveMask R) : H.IsProductive R :=
  IsProductive.step p (H.mem_productiveMask.1 hp)

/-- **The iterates from zero stay below the solve of the restriction to the productive part** at
every productive rule. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem iterate_zero_le_productionCountKeptChargedLfp
    (hγ : H.IsPositiveCharge γ) (hm : H.IsUnnormalizedShares m) (k : ℕ) {R : V}
    (hR : H.IsProductive R) :
    (H.chargedPhiAtShares γ m)^[k] 0 R ≤
      H.productionCountKeptChargedLfp γ m H.productiveMask R := by
  have hit : ∀ k S, 0 ≤ (H.productionCountKeptPhi γ m H.productiveMask)^[k] 0 S := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro S
      rw [Function.iterate_succ_apply']
      unfold productionCountKeptPhi
      exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ =>
        mul_nonneg (hm S p).le (inv_nonneg.2 (ChargedSolveDynamics.prodCharge_pos hγ ih p).le))
  have hY : ∀ S, 0 ≤ H.productionCountKeptChargedLfp γ m H.productiveMask S := fun S =>
    Real.iSup_nonneg fun k => hit k S
  have hfix : ∀ {R : V}, H.IsProductive R → H.productionCountKeptPhi γ m H.productiveMask
      (H.productionCountKeptChargedLfp γ m H.productiveMask) R =
        H.productionCountKeptChargedLfp γ m H.productiveMask R := by
    intro R hR
    have hPr := (H.restrictToProductive_isPreconditioned_productive hR).2
    have hγr : (H.restrictToProductive R hR).IsPositiveCharge
        (H.restrictToProductiveProdFun R hR γ) := fun T p => hγ T.1 p.1
    have hmr : (H.restrictToProductive R hR).IsUnnormalizedShares
        (H.restrictToProductiveProdFun R hR fun T p =>
          (H.maskDeg H.productiveMask T : ℝ) / (H.n T : ℝ) * m T p) := by
      intro T p
      have hk : 0 < H.maskDeg H.productiveMask T.1 :=
        Finset.card_pos.2 ⟨p.1, p.2⟩
      exact mul_pos (div_pos (Nat.cast_pos.2 hk)
        (Nat.cast_pos.2 (hk.trans_le (H.maskDeg_le_n _ T.1)))) (hm T.1 p.1)
    have hL : (H.restrictToProductive R hR).chargedLfp (H.restrictToProductiveProdFun R hR γ)
        (H.restrictToProductiveProdFun R hR fun T p =>
          (H.maskDeg H.productiveMask T : ℝ) / (H.n T : ℝ) * m T p) =
        fun T => H.productionCountKeptChargedLfp γ m H.productiveMask T.1 :=
      funext (restrictToProductive_chargedLfp hR γ m)
    have h := (ChargedLfp.isNonnegFixedPoint_chargedLfp hγr hmr hPr).2 (H.restrictStart R hR)
    rw [hL, restrictToProductive_chargedPhiAtShares hR γ m] at h
    exact h
  set A := H.productiveMask
  set Y := H.productionCountKeptChargedLfp γ m A
  induction k generalizing R with
  | zero => exact hY R
  | succ k ih =>
    set x := (H.chargedPhiAtShares γ m)^[k] 0
    have hx : ∀ S, 0 ≤ x S := ChargedLfp.iterate_zero_nonneg (fun T p => (hγ T p).le)
      (fun T p => (hm T p).le) k
    rw [Function.iterate_succ_apply',
      show Y R = H.productionCountKeptPhi γ m A Y R from (hfix hR).symm,
      chargedPhiAtShares_apply,
      productionCountKeptPhi_apply _ _ _ _ _]
    obtain ⟨q, hq⟩ := exists_mem_productiveMask_of_isProductive hR
    have hpos : 0 < ∑ p ∈ A R, m R p * (H.prodCharge γ Y p)⁻¹ :=
      Finset.sum_pos (fun p _ => mul_pos (hm R p)
        (inv_pos.2 (ChargedSolveDynamics.prodCharge_pos hγ hY p))) ⟨q, hq⟩
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_
    calc ∑ p ∈ A R, m R p * (H.prodCharge γ Y p)⁻¹
        ≤ ∑ p ∈ A R, m R p * (H.prodCharge γ x p)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hm R p).le
          refine inv_anti₀ (ChargedSolveDynamics.prodCharge_pos hγ hx p) ?_
          simp only [prodCharge]
          refine add_le_add le_rfl (Finset.sum_le_sum fun S _ => ?_)
          by_cases hS : H.mult R p S = 0
          · simp [hS]
          · exact mul_le_mul_of_nonneg_left (ih ((H.mem_productiveMask.1 hp) S hS))
              (Nat.cast_nonneg _)
      _ ≤ ∑ p, m R p * (H.prodCharge γ x p)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
            mul_nonneg (hm R p).le (inv_nonneg.2 (ChargedSolveDynamics.prodCharge_pos hγ hx p).le)

/-- **The iterates from zero converge at a productive rule** to the from-zero solve. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem tendsto_iterate_zero_chargedLfp_of_isProductive
    (hγ : H.IsPositiveCharge γ) (hm : H.IsUnnormalizedShares m) {R : V}
    (hR : H.IsProductive R) :
    Tendsto (fun k => (H.chargedPhiAtShares γ m)^[k] 0 R) atTop (𝓝 (H.chargedLfp γ m R)) := by
  have hmono := ChargedLfp.monotone_iterate_zero hγ hm
  rw [chargedLfp_apply]
  exact tendsto_atTop_ciSup (fun a b h => hmono h R)
    ⟨_, Set.forall_mem_range.2 fun k =>
      iterate_zero_le_productionCountKeptChargedLfp hγ hm k hR⟩

/-- **The iterates from zero diverge at a rule that is not productive**, at a share vector. Here `γ`
is a positive charge. -/
theorem tendsto_iterate_zero_atTop_of_not_isProductive
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) {S : V} (hS : ¬ H.IsProductive S) :
    Tendsto (fun k => (H.chargedPhiAtShares γ m)^[k] 0 S) atTop atTop := by
  classical
  have h := tendsto_chargedIter_atTop_of_not_isProductive hγ hm isFair_const_univ
    (x₀ := 0) (fun _ => le_rfl) (fun h => hS h)
  simpa only [chargedIter_univ_eq_iterate] using h

/-- **The from-zero solve is a fixed point of the production-count-kept operator at a productive
rule**: the productions with a reference that is not productive drop out of the harmonic mean in the
limit. Here `γ` is a positive charge and `m` a share vector. -/
theorem productionCountKeptPhi_chargedLfp_of_isProductive
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) {R : V} (hR : H.IsProductive R) :
    H.productionCountKeptPhi γ m H.productiveMask (H.chargedLfp γ m) R = H.chargedLfp γ m R := by
  classical
  set A := H.productiveMask
  set L := H.chargedLfp γ m
  set f := fun k => (H.chargedPhiAtShares γ m)^[k] 0 with hfdef
  have hL : ∀ S, 0 ≤ L S :=
    ChargedLfp.chargedLfp_nonneg (fun T p => (hγ T p).le) (fun T p => (hm.1 T p).le)
  have hf : ∀ k S, 0 ≤ f k S :=
    ChargedLfp.iterate_zero_nonneg (fun T p => (hγ T p).le) (fun T p => (hm.1 T p).le)
  have hterm : ∀ p : H.Production R, Tendsto (fun k => m R p * (H.prodCharge γ (f k) p)⁻¹)
      atTop (𝓝 (if p ∈ A R then m R p * (H.prodCharge γ L p)⁻¹ else 0)) := by
    intro p
    split_ifs with hp
    · have hc : Tendsto (fun k => H.prodCharge γ (f k) p) atTop (𝓝 (H.prodCharge γ L p)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => ?_)
        by_cases hS : H.mult R p S = 0
        · simp [hS]
        · exact (tendsto_iterate_zero_chargedLfp_of_isProductive hγ hm.1
            ((H.mem_productiveMask.1 hp) S hS)).const_mul _
      exact (hc.inv₀ (ChargedSolveDynamics.prodCharge_pos hγ hL p).ne').const_mul _
    · obtain ⟨S, hS, hSg⟩ : ∃ S, H.mult R p S ≠ 0 ∧ ¬ H.IsProductive S := by
        by_contra hc
        push Not at hc
        exact hp (H.mem_productiveMask.2 hc)
      have hc : Tendsto (fun k => H.prodCharge γ (f k) p) atTop atTop := by
        refine tendsto_atTop_mono (fun k => ?_)
          (tendsto_iterate_zero_atTop_of_not_isProductive hγ hm hSg)
        have h1 : (H.mult R p S : ℝ) * f k S ≤ ∑ T, (H.mult R p T : ℝ) * f k T :=
          Finset.single_le_sum (f := fun T => (H.mult R p T : ℝ) * f k T)
            (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hf k T)) (Finset.mem_univ S)
        have h2 : f k S ≤ (H.mult R p S : ℝ) * f k S :=
          le_mul_of_one_le_left (hf k S) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS)
        have h3 := hγ R p
        simp only [prodCharge]
        linarith
      simpa using (tendsto_inv_atTop_zero.comp hc).const_mul (m R p)
  have hsum : Tendsto (fun k => ∑ p, m R p * (H.prodCharge γ (f k) p)⁻¹) atTop
      (𝓝 (∑ p ∈ A R, m R p * (H.prodCharge γ L p)⁻¹)) := by
    have h := tendsto_finsetSum Finset.univ fun p _ => hterm p
    rwa [Finset.sum_ite_mem, Finset.univ_inter] at h
  obtain ⟨q, hq⟩ := exists_mem_productiveMask_of_isProductive hR
  have hD : 0 < ∑ p ∈ A R, m R p * (H.prodCharge γ L p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm.1 R p)
      (inv_pos.2 (ChargedSolveDynamics.prodCharge_pos hγ hL p))) ⟨q, hq⟩
  have hlim : Tendsto (fun k => f (k + 1) R) atTop
      (𝓝 ((H.n R : ℝ) / ∑ p ∈ A R, m R p * (H.prodCharge γ L p)⁻¹)) := by
    have heq : (fun k => f (k + 1) R) =
        fun k => (H.n R : ℝ) / ∑ p, m R p * (H.prodCharge γ (f k) p)⁻¹ := by
      funext k
      simp only [hfdef, Function.iterate_succ_apply']
      exact chargedPhiAtShares_apply
    rw [heq]
    exact tendsto_const_nhds.div hsum hD.ne'
  have hlim' : Tendsto (fun k => f (k + 1) R) atTop (𝓝 (L R)) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_iterate_zero_chargedLfp_of_isProductive hγ hm.1 hR)
  rw [productionCountKeptPhi_apply _ _ _ _ _]
  exact tendsto_nhds_unique hlim hlim'

/-- **At a share vector the solve at a productive rule is the solve of the restriction to the
productive part.** On a skeleton, at a positive charge and a share vector, the from-zero solve at
every productive rule equals the from-zero solve of the restriction to the productive part (the
productions whose references are all productive), at the inherited charge and the shares rescaled to
that restriction's production count. The statement gives it as the production-count-kept solve along
the productive mask, which is that solve (`restrictToProductive_chargedLfp`). -/
theorem chargedLfp_eq_productionCountKeptChargedLfp_productiveMask
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) {R : V} (hR : H.IsProductive R) :
    H.chargedLfp γ m R = H.productionCountKeptChargedLfp γ m H.productiveMask R := by
  have hL : ∀ S, 0 ≤ H.chargedLfp γ m S :=
    ChargedLfp.chargedLfp_nonneg (fun T p => (hγ T p).le) (fun T p => (hm.1 T p).le)
  refine le_antisymm ?_ ?_
  · rw [chargedLfp_apply]
    exact ciSup_le fun k => iterate_zero_le_productionCountKeptChargedLfp hγ hm.1 k hR
  · have hγr : (H.restrictToProductive R hR).IsPositiveCharge
        (H.restrictToProductiveProdFun R hR γ) := fun T p => hγ T.1 p.1
    have hmr : (H.restrictToProductive R hR).IsUnnormalizedShares
        (H.restrictToProductiveProdFun R hR fun T p =>
          (H.maskDeg H.productiveMask T : ℝ) / (H.n T : ℝ) * m T p) := by
      intro T p
      have hk : 0 < H.maskDeg H.productiveMask T.1 :=
        Finset.card_pos.2 ⟨p.1, p.2⟩
      exact mul_pos (div_pos (Nat.cast_pos.2 hk)
        (Nat.cast_pos.2 (hk.trans_le (H.maskDeg_le_n _ T.1)))) (hm.1 T.1 p.1)
    rw [show H.productionCountKeptChargedLfp γ m H.productiveMask R = _ from
      (restrictToProductive_chargedLfp hR γ m (H.restrictStart R hR)).symm]
    refine ChargedLfp.chargedLfp_le_of_isSupersolution hγr hmr
      (y := fun T => H.chargedLfp γ m T.1) ⟨fun T => hL T.1, fun T => ?_⟩ (H.restrictStart R hR)
    rw [restrictToProductive_chargedPhiAtShares hR γ m]
    set S := T.1
    by_cases hS : H.IsProductive S
    · exact (productionCountKeptPhi_chargedLfp_of_isProductive hγ hm hS).le
    · have hA : H.productiveMask S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
        hS (isProductive_of_mem_productiveMask hp)
      rw [productionCountKeptPhi_apply _ _ _ _ _, hA, Finset.sum_empty, div_zero]
      exact hL S

end Core


section ClosedShare

variable {G : Skeleton V}

/-- **The productive part of the support seen from a rule**: the restriction along the support of
a production function `m` (the productions of positive value, a plain family) at a rule `R` that
derives within it: the rules reached from `R` along productions of the support whose references
all derive within the support, with those productions. -/
abbrev productiveSupport (m : G.ProdFun) (R : V) (hR : G.IsMaskProductive (G.supportMask m) R) :
    Skeleton {T : V // T ∈ G.keptReachSet (G.supportMask m) R hR} :=
  G.restrictToKept (G.supportMask m) R hR

/-- The rule `R` as a rule of the productive part of the support seen from it. -/
abbrev productiveSupportStart (m : G.ProdFun) (R : V)
    (hR : G.IsMaskProductive (G.supportMask m) R) :
    {T : V // T ∈ G.keptReachSet (G.supportMask m) R hR} :=
  G.keptStart (G.supportMask m) R hR

/-- **The charge on the productive part of the support**: the charge `γ` read on the kept
productions. -/
noncomputable def productiveSupportCharge (γ m : G.ProdFun) (R : V)
    (hR : G.IsMaskProductive (G.supportMask m) R) : (G.productiveSupport m R hR).ProdFun :=
  G.keptProdFun (G.supportMask m) R hR γ

/-- **The shares on the productive part of the support**: the value of `m` at a kept production,
rescaled by `k_T/n_T` with `k_T` the number of kept productions of the rule `T` (those of the
support whose references all derive within it) and `n_T` its number of productions in `G`. -/
noncomputable def productiveSupportShares (m : G.ProdFun) (R : V)
    (hR : G.IsMaskProductive (G.supportMask m) R) : (G.productiveSupport m R hR).ProdFun :=
  G.keptProdFun (G.supportMask m) R hR fun T p =>
    ((G.keptProductiveMask (G.supportMask m) T).card : ℝ) / (G.n T : ℝ) * m T p

/-- The from-zero solve at nonnegative shares whose support keeps a production at every rule
is the support grammar's from-zero solve at the inherited charge and the face's own
shares. -/
theorem chargedLfp_eq_maskSub_chargedLfp_faceMult (γ m : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask m)) (hm : ∀ R (p : G.Production R), 0 ≤ m R p) :
    G.chargedLfp γ m = (G.maskSub (G.supportOf m hA)).chargedLfp
      (G.maskCharge γ (G.supportOf m hA)) (G.faceMult m hA) := by
  funext R
  rw [chargedLfp_apply, chargedLfp_apply,
    G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ m hA hm]

/-- **At a closed share vector the solve at a rule productive in the support grammar is the solve of
an admissible grammar with positive shares.** On a skeleton, at a positive charge and a closed share
vector `m`, the from-zero solve at every rule `R` that is productive in the support grammar of `m`
equals the from-zero solve, at `R`, of the productive part of the support seen from `R` (the
restriction along the support, preconditioned and productive:
`restrictToKept_isPreconditioned_productive`), at the inherited charge and the rescaled shares
`productiveSupportShares`, all positive (`isUnnormalizedShares_productiveSupportShares`, proved in
another module). The rule `R` derives within the support, read from its productivity in the support
grammar through the mask's presentation. -/
theorem chargedLfp_eq_productiveSupport_chargedLfp {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {R : V}
    (hR : (G.maskSub hm.support).IsProductive R) :
    G.chargedLfp γ m R =
      (G.productiveSupport m R ((G.maskPresentation hm.support).isProductive_iff.1
          hR)).chargedLfp
        (G.productiveSupportCharge γ m R ((G.maskPresentation hm.support).isProductive_iff.1
          hR))
        (G.productiveSupportShares m R ((G.maskPresentation hm.support).isProductive_iff.1
          hR))
        (G.productiveSupportStart m R ((G.maskPresentation hm.support).isProductive_iff.1
          hR)) := by
  classical
  set F := G.maskSub hm.support
  rw [chargedLfp_eq_maskSub_chargedLfp_faceMult γ m hm.2.isKeptSet_supportMask hm.1,
    chargedLfp_eq_productionCountKeptChargedLfp_productiveMask
      (G.isPositiveCharge_maskCharge γ hγ _)
      (G.isShareVector_faceMult m hm) hR]
  refine (restrictToProductive_chargedLfp (F := F) hR _ _ (F.restrictStart R hR)).symm.trans ?_
  set e := (G.maskPresentation hm.support).restrictIso R hR
  refine ((e.toReachAgreement (F.restrictStart R hR)).chargedLfp_eq (fun _ _ _ => rfl)
    (fun S _ p => ?_) _ .refl).symm
  have hk : F.maskDeg F.productiveMask S.1 =
      (G.keptProductiveMask (G.supportMask m) S.1).card := by
    have h := Fintype.card_congr ((G.maskPresentation hm.support).restrictProdEquiv S.1)
    simp only [Fintype.card_coe] at h
    exact h
  have hd : F.n S.1 = G.maskDeg (G.supportMask m) S.1 := Fintype.card_coe _
  have hd0 : (G.maskDeg (G.supportMask m) S.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem p.1.2)
  change (_ : ℝ) / _ * _ = (F.maskDeg F.productiveMask S.1 : ℝ) / (F.n S.1 : ℝ) *
    ((G.maskDeg (G.supportMask m) S.1 : ℝ) / (G.n S.1 : ℝ) * m S.1 p.1.1)
  rw [hk, hd, ← mul_assoc, div_mul_div_cancel₀ hd0]
  rfl

/-- **The iterates from zero are bounded exactly at the rules productive in the support
grammar.** On a skeleton, at a positive charge and a closed share vector `m`, the
iterates of the operator from zero are bounded above at a rule if and only if the rule is
productive in the support grammar of `m`; at the other rules they tend to infinity
(`tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive`). -/
theorem bddAbove_iterate_zero_iff_isProductive {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) (R : V) :
    BddAbove (Set.range fun k => (G.chargedPhiAtShares γ m)^[k] 0 R) ↔
      (G.maskSub hm.support).IsProductive R := by
  have hγF := G.isPositiveCharge_maskCharge γ hγ hm.support
  have hmF := G.isShareVector_faceMult m hm
  rw [G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ m hm.2.isKeptSet_supportMask
    hm.1]
  constructor
  · intro hb
    by_contra hR
    exact not_bddAbove_of_tendsto_atTop (tendsto_iterate_zero_atTop_of_not_isProductive hγF
      hmF fun h => hR h) hb
  · intro hR
    exact ⟨_, Set.forall_mem_range.2 fun k => iterate_zero_le_productionCountKeptChargedLfp
      hγF hmF.1 k hR⟩

/-- **At a rule not productive in the support grammar the least fixed point is infinite**: on a
skeleton, at a positive charge and a closed share vector `m`, the iterates of the
operator from zero tend to infinity at every rule that is not productive in the support grammar
of `m`. -/
theorem tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {R : V}
    (hR : ¬ (G.maskSub hm.support).IsProductive R) :
    Tendsto (fun k => (G.chargedPhiAtShares γ m)^[k] 0 R) atTop atTop := by
  rw [G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ m hm.2.isKeptSet_supportMask
    hm.1]
  exact tendsto_iterate_zero_atTop_of_not_isProductive
    (G.isPositiveCharge_maskCharge γ hγ _) (G.isShareVector_faceMult m hm)
    fun h => hR h

/-- **Every finite solved charge at a closed share vector with data in a ring is algebraic over
it.** On a skeleton, at a positive charge and a closed share vector `m` (zeros allowed, no
hypothesis on the support grammar), the charge and the shares both with values in the image of a
commutative ring `K`, the from-zero solve at every rule that is productive in the support grammar of
`m` is algebraic over `K`. At the other rules the iterates from zero tend to infinity
(`tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive`). -/
theorem isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range {K : Type*}
    [CommRing K] [Algebra K ℝ] {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) {R : V} (hR : (G.maskSub hm.support).IsProductive R) :
    IsAlgebraic K (G.chargedLfp γ m R) := by
  by_cases hinj : Function.Injective (algebraMap K ℝ)
  swap
  · exact (Algebra.isAlgebraic_of_not_injective hinj).isAlgebraic _
  have : IsDomain K := hinj.isDomain (algebraMap K ℝ)
  have : FaithfulSMul K ℝ := (faithfulSMul_iff_algebraMap_injective K ℝ).2 hinj
  let : Algebra (FractionRing K) ℝ := FractionRing.liftAlgebra K ℝ
  have hmap : ∀ x : K, algebraMap K ℝ x = algebraMap (FractionRing K) ℝ
      (algebraMap K (FractionRing K) x) := fun x ↦
    IsScalarTower.algebraMap_apply K (FractionRing K) ℝ x
  rw [IsFractionRing.isAlgebraic_iff K (FractionRing K) ℝ]
  have hK := G.restrictToKept_isPreconditioned_productive (G.supportMask m)
    ((G.maskPresentation hm.support).isProductive_iff.1
      hR)
  rw [chargedLfp_eq_productiveSupport_chargedLfp hγ hm hR]
  refine isAlgebraic_chargedLfp_of_mem_range hK.2 ?_ ?_ ?_ ?_ _
  · intro T p
    obtain ⟨q, hq⟩ := hγq T.1 p.1
    exact ⟨algebraMap K (FractionRing K) q, (hmap q).symm.trans hq⟩
  · intro T p
    obtain ⟨q, hq⟩ := hmq T.1 p.1
    refine ⟨((G.keptProductiveMask (G.supportMask m) T.1).card : FractionRing K) / G.n T.1 *
      algebraMap K (FractionRing K) q, ?_⟩
    change _ = ((G.keptProductiveMask (G.supportMask m) T.1).card : ℝ) / G.n T.1 * m T.1 p.1
    rw [← hq, hmap]
    simp only [map_mul, map_div₀, map_natCast]
  · intro T p
    exact hγ T.1 p.1
  · intro T p
    have hk : 0 < (G.keptProductiveMask (G.supportMask m) T.1).card :=
      Finset.card_pos.2 ⟨p.1, p.2⟩
    exact mul_pos (div_pos (Nat.cast_pos.2 hk)
        (Nat.cast_pos.2 (hk.trans_le (Finset.card_le_univ _))))
      ((G.mem_supportMask m p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1)

/-- **Every finite solved charge at a rational closed share vector is algebraic.** At a positive
rational charge and a closed share vector `m` (zeros allowed, no hypothesis on the support grammar)
with rational values, the from-zero solve at every rule that is productive in the support grammar of
`m` is an algebraic number. At the other rules the iterates from zero tend to infinity
(`tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive`). -/
theorem isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_rat
    {γ m : G.ProdFun} (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {R : V}
    (hR : (G.maskSub hm.support).IsProductive R) :
    IsAlgebraic ℚ (G.chargedLfp γ m R) :=
  isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm hR

end ClosedShare

end Skeleton

end PricedGrammars
