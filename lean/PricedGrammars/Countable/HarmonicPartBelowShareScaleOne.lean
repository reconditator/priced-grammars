/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.HarmonicPart
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ClosedShareLimit
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The harmonic part from above below a share profile

On a computable presentation of productive skeletons, at a computable charge with a floor and
computable unnormalised shares of share scale at most one at every rule, the harmonic part at the
least fixed point is upper semicomputable, uniformly in the parameter and the rule. At a share
profile it is the least fixed point minus the expected charge; below share scale one the difference
holds the potential of the share scale's deficit too, so the harmonic part is approximated directly:
it is the infimum over `n` of `M^n x`, and each `M^n x` is the limit, from above, of the same
expression at rows and vectors of fractions.

## Main results

* `CountableSkeleton.ComputablePresentation.exists_computable_pow_meanMatrix_smul` — the powers of
  the mean matrix of a computable row acting on a computable vector are named by fraction codes,
  jointly in the parameter, the power and the rule.
* `CountableSkeleton.tendsto_pow_meanMatrix_smul` — at finitely many productions at every rule the
  powers of the mean matrix acting on a vector are continuous in the row and the vector, at finite
  limits.
* `CountableSkeleton.ComputablePresentation.isUpperSemicomputable_harmonicPart_of_shareScale_le_one`
  — the harmonic part at the least fixed point is upper semicomputable at share scale at most one.

## Modeling decisions

* **The approximants** use the iterates of the charged operator from infinity as the vector, and
  the pricing row with those iterates in the numerator and the iterates from zero in the
  denominator.

## Scope

* Every skeleton of the family is assumed productive.

## Tags

countable skeleton, computable presentation, harmonic part, semicomputable, share scale
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The powers of the mean matrix are continuous in the row and the vector**, at finitely many
productions at every rule: along any filter, where the rows converge at every production to a finite
limit and the vectors at every rule to a finite limit, `M_{Q_j}^n • v_j` converges at every rule to
`M_Q^n • v`, and that limit is finite. -/
theorem tendsto_pow_meanMatrix_smul {V : Type*} {G : CountableSkeleton V}
    (hrow : G.HasFiniteProductions) {ι : Type*} {l : Filter ι}
    {Qt : ι → ∀ R, G.Production R → ℝ≥0∞} {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Tendsto (fun t => Qt t R p) l (𝓝 (Q R p))) (hQt : ∀ R p, Q R p ≠ ⊤)
    {vt : ι → V → ℝ≥0∞} {v : V → ℝ≥0∞} (hv : Tendsto vt l (𝓝 v)) (hvt : ∀ R, v R ≠ ⊤) (n : ℕ) :
    Tendsto (fun t => G.meanMatrix (Qt t) ^ n • vt t) l (𝓝 (G.meanMatrix Q ^ n • v)) ∧
      ∀ R, (G.meanMatrix Q ^ n • v) R ≠ ⊤ := by
  induction n with
  | zero => simpa using ⟨hv, hvt⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs : ∀ R (p : G.Production R),
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (G.meanMatrix Q ^ n • v) S ≠ ⊤ :=
      fun R p => ENNReal.sum_ne_top.mpr fun S _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ih2 S)
    simp only [pow_succ', mul_smul]
    refine ⟨tendsto_pi_nhds.mpr fun R => ?_, fun R => ?_⟩
    · have := hrow R
      have := Fintype.ofFinite (G.Production R)
      simp only [meanMatrix_smul_apply, tsum_fintype]
      exact tendsto_finsetSum _ fun p _ => ENNReal.Tendsto.mul (hQ R p) (Or.inr (hs R p))
        (tendsto_sum_mult_mul_of_tendsto ih1 p) (Or.inr (hQt R p))
    · have := hrow R
      have := Fintype.ofFinite (G.Production R)
      rw [meanMatrix_smul_apply, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (hQt R p) (hs R p)

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

open Computable in
/-- **The powers of the mean matrix acting on a vector of fractions are computable**: on a
computable presentation, at a row function that is a computable row and a vector named by fraction
codes computable jointly in the parameter and the rule, `M_Q^n • z` is named by fraction codes
computable jointly in the parameter, the power `n` and the rule. -/
theorem exists_computable_pow_meanMatrix_smul (P : ComputablePresentation G)
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q)
    {z : α → V → FracCode} (hz : Computable₂ z) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R, ENNReal.ofFracCode (c a (n, R)) =
      ((G a).meanMatrix (Q a) ^ n • fun S ↦ ENNReal.ofFracCode (z a S)) R := by
  obtain ⟨cQ, hcQ, hQ⟩ := hQ
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  let step (a : α) (R : V) (cx : V → FracCode) : FracCode :=
    FracCode.sum ((List.range (P.refLists a R).length).map fun i ↦
      FracCode.mul (cQ a (R, i)) (FracCode.sum (((P.refLists a R).getD i []).map cx)))
  have hstep : ∀ a R cx, ENNReal.ofFracCode (step a R cx) =
      ((G a).meanMatrix (Q a) • fun S ↦ ENNReal.ofFracCode (cx S)) R := by
    intro a R cx
    have h0 : ((G a).chargePerNode (fun _ _ ↦ 0) (Q a) +
        (G a).meanMatrix (Q a) • fun S ↦ ENNReal.ofFracCode (cx S)) R =
        ((G a).meanMatrix (Q a) • fun S ↦ ENNReal.ofFracCode (cx S)) R := by
      simp [chargePerNode]
    rw [← h0, chargePerNode_add_meanMatrix_smul_apply, P.tsum_eq_sum_range
      (φ := fun i ↦ ENNReal.ofFracCode (cQ a (R, i)) *
        (((P.refLists a R).getD i []).map fun S ↦ ENNReal.ofFracCode (cx S)).sum)
      fun p ↦ by rw [hQ, P.prodCharge_eq, P.prodRefList_eq_getD, ENNReal.coe_zero, zero_add]]
    simp [step, List.map_map, Function.comp_def]
  let f : α → ℕ → V → FracCode := fun a n ↦
    Nat.rec (motive := fun _ ↦ V → FracCode) (z a) (fun _ ih R ↦ step a R ih) n
  have hfs : ∀ a n R, f a (n + 1) R = step a R (f a n) := fun _ _ _ ↦ rfl
  have hval : ∀ a n R, ENNReal.ofFracCode (f a n R) =
      ((G a).meanMatrix (Q a) ^ n • fun S ↦ ENNReal.ofFracCode (z a S)) R := by
    intro a n
    induction n with
    | zero => exact fun R ↦ by rw [pow_zero, one_smul]; rfl
    | succ n ih =>
      intro R
      rw [hfs, hstep, (funext ih : (fun S ↦ ENNReal.ofFracCode (f a n S)) = _), pow_succ',
        mul_smul]
  refine ⟨fun a q ↦ f a q.1 q.2, ?_, fun a n R ↦ hval a n R⟩
  have hrows : Computable fun x : α × ℕ × V × List (V × FracCode) ↦ P.refLists x.1 x.2.2.1 :=
    P.computable_rows.comp fst (fst.comp (snd.comp snd))
  have hbody : Computable fun y : (α × ℕ × V × List (V × FracCode)) × ℕ ↦
      (P.refLists y.1.1 y.1.2.2.1).getD y.2 [] :=
    (Primrec.list_getD []).to_comp.comp (hrows.comp fst) snd
  have hlook : Computable₂ fun (y : (α × ℕ × V × List (V × FracCode)) × ℕ) (S : V) ↦
      (y.1.2.2.2.lookup S).getD (none : FracCode) :=
    (option_getD (listLookup.comp snd (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
      (const none)).to₂
  have hterm : Computable₂ fun (x : α × ℕ × V × List (V × FracCode)) (i : ℕ) ↦
      FracCode.mul (cQ x.1 (x.2.2.1, i))
        (FracCode.sum (((P.refLists x.1 x.2.2.1).getD i []).map
          fun S ↦ (x.2.2.2.lookup S).getD (none : FracCode))) :=
    (FracCode.primrec₂_mul.to_comp.comp
      (hcQ.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
      (FracCode.primrec_sum.to_comp.comp (list_map hbody hlook))).to₂
  have hg : Computable₂ fun (a : α) (q : ℕ × V × List (V × FracCode)) ↦
      step a q.2.1 fun S ↦ (q.2.2.lookup S).getD (none : FracCode) :=
    (FracCode.primrec_sum.to_comp.comp
      (list_map (Primrec.list_range.to_comp.comp (list_length.comp hrows)) hterm)).to₂
  refine nat_local_rec_graph f (l := fun a R ↦ (P.refLists a R).flatten)
    (z := z) (Primrec.list_flatten.to_comp.comp P.computable_rows)
    hz hg (fun _ _ ↦ rfl) fun a n R ↦ ?_
  rw [hfs]
  refine congrArg FracCode.sum (List.map_congr_left fun i hi ↦ ?_)
  refine congrArg (fun L ↦ FracCode.mul _ (FracCode.sum L))
    (List.map_congr_left fun S hS ↦ ?_)
  have hmem : (P.refLists a R).getD i [] ∈ P.refLists a R := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.1 hi),
      Option.getD_some]
    exact List.getElem_mem _
  rw [List.lookup_graph _ (List.mem_flatten.2 ⟨_, hmem, hS⟩)]
  rfl

open Computable in
/-- **The harmonic part at the least fixed point is upper semicomputable at share scale at most
one**, uniformly in the parameter and the rule: on a computable presentation of productive
skeletons, at a charge and shares that are computable rows, with a charge floor and unnormalised
shares of share scale at most one at every rule in every skeleton of the family. No share profile
is asked. -/
theorem isUpperSemicomputable_harmonicPart_of_shareScale_le_one (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hG : ∀ a, (G a).Productive) (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hfl : ∀ a, (G a).HasChargeFloor (γ a)) (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (G q.1).harmonicPart (γ q.1) (m q.1) ((G q.1).chargedLfp (γ q.1) (m q.1)) q.2 := by
  obtain ⟨clo, hclo, hlo⟩ := P.exists_computable_iterate_zero hγ hm
  obtain ⟨chi, hchi, hhi⟩ := P.exists_computable_iterate_top hγ hm
  -- the rows above the pricing output: upper iterates above, lower iterates below
  let Qa : ∀ (a : α) (_ : ℕ) (R : V), (G a).Production R → ℝ≥0∞ := fun a j R p ↦
    m a R p * ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ R *
      ((G a).prodCharge (γ a) (((G a).chargedPhiAtShares (γ a) (m a))^[j] 0) p)⁻¹
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm''⟩ := hm
  have hQa : (P.comp (f := Prod.fst) (β := α × ℕ) Computable.fst).IsComputableRow
      fun b ↦ Qa b.1 b.2 := by
    refine ⟨fun b q ↦ FracCode.div (FracCode.mul (cm b.1 q) (chi b.1 (b.2, q.1)))
      (FracCode.add (cγ b.1 q) (FracCode.sum (((P.refLists b.1 q.1).getD q.2 []).map
        fun S ↦ clo b.1 (b.2, S)))), ?_, fun b R p ↦ ?_⟩
    · have hlist : Computable fun y : (α × ℕ) × V × ℕ ↦ (P.refLists y.1.1 y.2.1).getD y.2.2 [] :=
        (Primrec.list_getD []).to_comp.comp
          (P.computable_rows.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)
      have hclo' : Computable₂ fun (y : (α × ℕ) × V × ℕ) (S : V) ↦ clo y.1.1 (y.1.2, S) :=
        hclo.comp (fst.comp (fst.comp fst)) ((snd.comp (fst.comp fst)).pair snd)
      exact FracCode.primrec₂_div.to_comp.comp
        (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) snd)
          (hchi.comp (fst.comp fst) ((snd.comp fst).pair (fst.comp snd))))
        (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) snd)
          (FracCode.primrec_sum.to_comp.comp (list_map hlist hclo')))
    · change Qa b.1 b.2 R p = ENNReal.ofFracCode (FracCode.div
        (FracCode.mul (cm b.1 (R, P.prodEquiv b.1 R p)) (chi b.1 (b.2, R)))
        (FracCode.add (cγ b.1 (R, P.prodEquiv b.1 R p))
          (FracCode.sum (((P.refLists b.1 R).getD (P.prodEquiv b.1 R p) []).map
            fun S ↦ clo b.1 (b.2, S)))))
      simp only [Qa, ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
        ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, hlo, hhi, P.prodCharge_eq,
        P.prodRefList_eq_getD, hm'', hγ' b.1 R p, div_eq_mul_inv]
  obtain ⟨c, hc, hcv⟩ := (P.comp (f := Prod.fst) (β := α × ℕ)
    Computable.fst).exists_computable_pow_meanMatrix_smul hQa (z := fun b S ↦ chi b.1 (b.2, S))
      (hchi.comp (fst.comp fst) ((snd.comp fst).pair snd))
  have hcv' : ∀ a j n R, ENNReal.ofFracCode (c (a, j) (n, R)) =
      ((G a).meanMatrix (Qa a j) ^ n • ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤) R :=
    fun a j n R ↦ (hcv (a, j) n R).trans (by simp only [hhi])
  have key : ENNReal.IsUpperSemicomputable fun q : α × V ↦ ⨅ n, ⨅ j,
      ((G q.1).meanMatrix (Qa q.1 j) ^ n • ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] ⊤)
        q.2 := by
    refine ENNReal.IsUpperSemicomputable.iInf (y := fun (q : α × V) n ↦ ⨅ j,
      ((G q.1).meanMatrix (Qa q.1 j) ^ n • ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] ⊤)
        q.2) ⟨fun r j ↦ c (r.1.1, j) (r.2, r.1.2), ?_, fun r ↦ iInf_congr fun j ↦
          (hcv' _ _ _ _).symm⟩
    exact hc.comp ((fst.comp (fst.comp fst)).pair snd)
      ((snd.comp fst).pair (snd.comp (fst.comp fst)))
  refine (congrArg ENNReal.IsUpperSemicomputable (funext fun q ↦ ?_)).mp key
  obtain ⟨a, R⟩ := q
  dsimp only
  set x := (G a).chargedLfp (γ a) (m a) with hx
  have hxlo : x = ⨆ j, ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 :=
    chargedLfp_eq_iSup_iterate ((hfl a).hasPerRuleChargeFloor.hasPositiveRuleFloor fun R ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (hms a R))
  have hxhi : x = ⨅ j, ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ :=
    (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one (hm' a) (hfl a)
      (hms a)).symm.trans (gfp_eq_iInf_iterate_top _ _)
  have hfin : ∀ S, x S ≠ ⊤ := fun S h ↦
    (chargedLfp_eq_top_iff_not_isProductive (hm' a) (hfl a) (hms a)).1 h (hG a S)
  have hpos : ∀ S (p : (G a).Production S), (γ a S p : ℝ≥0∞) ≠ 0 := fun S p ↦
    ENNReal.coe_ne_zero.mpr ((hfl a).hasPerRuleChargeFloor.isPositiveCharge S p).ne'
  have hle : ∀ j, x ≤ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ := fun j ↦
    hxhi.trans_le (iInf_le _ j)
  have hge : ∀ j, ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 ≤ x := fun j ↦
    (le_iSup (fun j ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0) j).trans hxlo.ge
  have hPx : ∀ S p, (G a).pricingOutput (γ a) (m a) x S p =
      m a S p * x S * ((G a).prodCharge (γ a) x p)⁻¹ := fun S p ↦ by
    rw [pricingOutput_apply, div_eq_mul_inv]
  have hQge : ∀ j, (G a).meanMatrix ((G a).pricingOutput (γ a) (m a) x) ≤
      (G a).meanMatrix (Qa a j) := fun j S T ↦ by
    rw [meanMatrix_apply, meanMatrix_apply]
    refine ENNReal.tsum_le_tsum fun p ↦ mul_le_mul' ?_ le_rfl
    rw [hPx]
    exact mul_le_mul' (mul_le_mul' le_rfl (hle j S))
      (ENNReal.inv_le_inv.mpr (prodCharge_mono _ (hge j) p))
  have hthi : Tendsto (fun j ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤) atTop (𝓝 x) :=
    hxhi ▸ tendsto_atTop_iInf (antitone_iterate_top _ _)
  have htlo : Tendsto (fun j ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0) atTop (𝓝 x) :=
    hxlo ▸ tendsto_atTop_iSup (monotone_iterate_zero _ _)
  have hinv : ∀ S (p : (G a).Production S), ((G a).prodCharge (γ a) x p)⁻¹ ≠ ⊤ := fun S p ↦
    ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hpos S p))
      (le_prodCharge (γ a) x p)))
  have hmx : ∀ S (p : (G a).Production S), m a S p * x S ≠ ⊤ := fun S p ↦
    ENNReal.mul_ne_top (hm' a S p).2 (hfin S)
  have hQlim : ∀ S p, Tendsto (fun j ↦ Qa a j S p) atTop
      (𝓝 ((G a).pricingOutput (γ a) (m a) x S p)) := fun S p ↦ by
    rw [hPx]
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (tendsto_pi_nhds.mp hthi S)
      (Or.inr (hm' a S p).2)) (Or.inr (hinv S p))
      (tendsto_const_nhds.add (tendsto_sum_mult_mul_of_tendsto htlo p)).inv (Or.inr (hmx S p))
  have hPt : ∀ S p, (G a).pricingOutput (γ a) (m a) x S p ≠ ⊤ := fun S p ↦ by
    rw [hPx]
    exact ENNReal.mul_ne_top (hmx S p) (hinv S p)
  rw [harmonicPart_apply]
  refine iInf_congr fun n ↦ le_antisymm ?_ (le_iInf fun j ↦ ?_)
  · have h := (tendsto_pow_meanMatrix_smul (P.hasFiniteProductions a) hQlim hPt hthi hfin n).1
    exact ge_of_tendsto' (tendsto_pi_nhds.mp h R) fun j ↦ iInf_le _ j
  · have hind : ∀ k, (G a).meanMatrix ((G a).pricingOutput (γ a) (m a) x) ^ k • x ≤
        (G a).meanMatrix (Qa a j) ^ k • ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ := by
      intro k
      induction k with
      | zero => simpa using hle j
      | succ k ih =>
        rw [pow_succ', mul_smul, pow_succ', mul_smul]
        exact (NonnegKernel.smul_mono_right _ ih).trans (NonnegKernel.smul_mono_left (hQge j) _)
    exact hind n R

end ComputablePresentation

end CountableSkeleton

end PricedGrammars

end

end
