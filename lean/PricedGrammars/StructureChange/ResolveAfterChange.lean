/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.ChangeRecord
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# Re-solving after a change: what is carried, and the one-row test after an addition

After a change of grammar the solved charges of the old grammar are often already the new
ones, or bound them from one side. This file proves the case of an addition; the other cases are
other modules' lemmas, listed here as pointers.

* Along a coarsening whose production maps are onto (a duplication's forgetting arrow, the
  annotation's erasing arrow), the from-zero solves of the fine grammar at the
  pulled-back charge and the tied shares (each fine production takes its image's share, spread
  evenly over the fibre and rescaled; on these arrows, the refined shares) are the coarse ones read
  at the image rule (`GrammarCoarsening.Coarsening.chargedLfp_eq_tiedState` of
  `CoarseningPricing`).
* Along a cut-preserving coarsening with bijective production maps, when a cost family charges the
  fine grammar with the pullback of its charge on the coarse grammar, the solved charges of the base
  readout of the fine grammar are the coarse ones read at the image rule
  (`GrammarCoarsening.Coarsening.familyReadout_solvedCharge_tied` of `BisimulationMergeComponents`).
* After a composition, at the composed charge and shares, the substituted grammar keeps its
  from-zero solve, and so does every rule of the outer grammar that does not reach the substituted
  rule (`Skeleton.composeGraph_chargedLfp_inr`, `Skeleton.composeGraph_chargedLfp_inl_of_not_reach`,
  of `UnionComposeFamilies`).
* This file: after adding productions at some rules, with any references and surcharges (the
  unmask `G⁺` of `G` by a record of productions), the old solved charges are a supersolution
  (subsolution) of the new operator exactly when the operator's row at every rule gaining a
  production is at most (at least) the old value there; hence the new solved charges lie below
  (above) the old ones, and they are equal exactly when every such row is an equality. With one
  production added at a rule and equal shares, the row test reads: the production charge of the
  added production at the old solved charges is at most (at least) the old solved charge of the
  rule. The lift of a set of blocks is such an addition.

## Main results

* `ChangeRecord.unmask_chargedPhiAtShares_chargedLfp_of_isEmpty` — at a rule gaining no production
  the new row returns the old solved charge.
* `ChangeRecord.unmask_isSupersolution_chargedLfp_iff`,
  `ChangeRecord.unmask_isSubsolution_chargedLfp_iff` — `G` admissible, `m` a share vector, the new
  charge and the handed-on shares agreeing with `γ` and `m` at every rule gaining no production:
  the supersolution and subsolution tests.
* `ChangeRecord.unmask_chargedLfp_le_of_forall`, `ChangeRecord.le_unmask_chargedLfp_of_forall`,
  `ChangeRecord.unmask_chargedLfp_eq_iff` — with the new charge positive and the handed-on shares a
  share vector besides: the two comparisons and the equality criterion.
* `ChangeRecord.unmask_chargedPhiAtShares_compare_iff_of_equalShares` — for an admissible `G`, equal
  shares on both sides and a positive new charge: the reading at a rule that gains exactly one
  production and on whose old productions the new charge is `γ`.
* `BlockLift.liftGraph_eq_unmask` — the lifted skeleton `G[ℬ]` is the unmask of `G` by the record
  of its blocks.

## Modeling decisions

* **Pricing coordinates only.** Every object is a charge, a share vector, the from-zero
  solves or the charged operator; no probability is read or edited.
* **Carried vectors.** A vector carried along a coarsening is `tiedState`, the coarse
  vector read at the image rule; the carried shares are `tiedShareLift`, the carried charge
  `pullProdFun`.
* **The addition.** An addition is `ChangeRecord.unmask G r`, for any record `r` of productions
  (`ChangeRecord.DeletedProductions`: at every rule finitely many, with their references and
  surcharges); its old productions keep their references, so a rule without an added production
  keeps its row whenever the new charge and shares agree with the old ones on it.
* **Admissibility.** The addition statements assume `G` admissible so that the old solved
  charges are the fixed point of `G` and are positive.

## Scope

* The one-production reading is stated at equal shares on both sides, at a rule on whose old
  productions the new charge is `γ`.
* Convergence of an iteration started from the carried vector is not treated here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

/-- **A lift is an addition of productions**: the lifted skeleton `G[ℬ]` is the unmask of `G` by
the record that holds, at every rule, the blocks of `ℬ` rooted there, each with its frontier
multiplicities and its summed surcharge. -/
theorem liftGraph_eq_unmask {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (ℬ : BlockSet G) :
    liftGraph G ℬ = ChangeRecord.unmask G
      { Del := fun R => blocksAt G ℬ R
        delFin := fun _ => inferInstance
        delMult := fun _ β S => β.1.frontierMult S
        delCost := fun _ β => β.1.nodeSum G.cost
        delCost_nonneg := fun _ β => nodeSum_nonneg G.cost_nonneg β.1 } := by
  unfold liftGraph ChangeRecord.unmask
  congr 1
  · funext R e S; cases e <;> rfl
  · funext R e; cases e <;> rfl

end BlockLift

namespace ChangeRecord

open Skeleton

variable {V : Type} [Fintype V] (G : Skeleton V) (s : V) (γ m : G.ProdFun)
  (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
  (r : DeletedProductions V) (γ' m' : (unmask G r).ProdFun)
  (hold : ∀ R, IsEmpty (r.Del R) → ∀ p : G.Production R, γ' R (Sum.inl p) = γ R p)
  (hrows : ∀ R, IsEmpty (r.Del R) → ∀ p : G.Production R, m' R (Sum.inl p) = m R p)
  (hγ' : (unmask G r).IsPositiveCharge γ') (hm' : (unmask G r).IsShareVector m')

include hadm hm hold hrows in
/-- **At a rule gaining no production the new row returns the old solved charge.** Here `G` is
admissible from `s` at the charge `γ`, `m` is a share vector, and the new charge `γ'` and shares
`m'` agree with `γ` and `m` at every rule that gains no production. -/
theorem unmask_chargedPhiAtShares_chargedLfp_of_isEmpty (R : V) (hR : IsEmpty (r.Del R)) :
    (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R = G.chargedLfp γ m R := by
  rw [← (ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos hm.1 hadm.productive).2 R]
  let _ := r.delFin R
  have hc : (unmask G r).n R = G.n R := by
    change Fintype.card (G.Production R ⊕ r.Del R) = Fintype.card (G.Production R)
    simp
  rw [chargedPhiAtShares, chargedPhiAtShares, hc]
  congr 1
  change ∑ e : G.Production R ⊕ r.Del R, _ = _
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := r.Del R), Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hrows R hR p]
  congr 2
  change γ' R (Sum.inl p) + _ = γ R p + _
  rw [hold R hR p]
  rfl

include hadm hm hold hrows in
/-- **The supersolution test after an addition.** With `G` admissible at `γ`, `m` a share vector,
and the new charge `γ'` and shares `m'` agreeing with `γ` and `m` at every rule gaining no
production, the old solved charges `Γ̄` are a supersolution of the new operator exactly when the
new row at every rule gaining a production is at most `Γ̄` there. -/
theorem unmask_isSupersolution_chargedLfp_iff :
    (unmask G r).IsSupersolution γ' m' (G.chargedLfp γ m) ↔
      ∀ R, Nonempty (r.Del R) →
        (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R ≤ G.chargedLfp γ m R :=
  ⟨fun h R _ => h.2 R, fun h =>
    ⟨(ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos hm.1 hadm.productive).1, fun R =>
      (isEmpty_or_nonempty (r.Del R)).elim
        (fun hR => (unmask_chargedPhiAtShares_chargedLfp_of_isEmpty G s γ m hadm hm r γ' m'
          hold hrows R hR).le) (h R)⟩⟩

include hadm hm hold hrows in
/-- **The subsolution test after an addition.** With `G` admissible at `γ`, `m` a share vector,
and the new charge `γ'` and shares `m'` agreeing with `γ` and `m` at every rule gaining no
production, the old solved charges `Γ̄` are a subsolution of the new operator exactly when the
new row at every rule gaining a production is at least `Γ̄` there. -/
theorem unmask_isSubsolution_chargedLfp_iff :
    (unmask G r).IsSubsolution γ' m' (G.chargedLfp γ m) ↔
      ∀ R, Nonempty (r.Del R) →
        G.chargedLfp γ m R ≤ (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R :=
  ⟨fun h R _ => h.2 R, fun h =>
    ⟨(ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos hm.1 hadm.productive).1, fun R =>
      (isEmpty_or_nonempty (r.Del R)).elim
        (fun hR => (unmask_chargedPhiAtShares_chargedLfp_of_isEmpty G s γ m hadm hm r γ' m'
          hold hrows R hR).ge) (h R)⟩⟩

include hadm hm hold hrows hγ' hm' in
/-- **A passed supersolution test puts the new solved charges below the old ones**: when the new row
at every rule gaining a production is at most the old solved charge there, the new from-zero solves
are at most the old ones everywhere. Here `G` is admissible from `s` at the charge `γ`, `m` is a
share vector, and `γ'` and `m'` are a positive charge and a share vector of the skeleton with the
restored productions, which agree with `γ` and `m` at every rule that gains none. -/
theorem unmask_chargedLfp_le_of_forall
    (h : ∀ R, Nonempty (r.Del R) →
      (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R ≤ G.chargedLfp γ m R) (R : V) :
    (unmask G r).chargedLfp γ' m' R ≤ G.chargedLfp γ m R :=
  ChargedLfp.chargedLfp_le_of_isSupersolution hγ' hm'.1
    ((unmask_isSupersolution_chargedLfp_iff G s γ m hadm hm r γ' m' hold hrows).2 h) R

include hadm hm hold hrows hγ' hm' in
/-- **A passed subsolution test puts the new solved charges above the old ones**: when the new row
at every rule gaining a production is at least the old solved charge there, the new from-zero solves
are at least the old ones everywhere. Here `G` is admissible from `s` at the charge `γ`, `m` is a
share vector, and `γ'` and `m'` are a positive charge and a share vector of the skeleton with the
restored productions, which agree with `γ` and `m` at every rule that gains none. -/
theorem le_unmask_chargedLfp_of_forall
    (h : ∀ R, Nonempty (r.Del R) →
      G.chargedLfp γ m R ≤ (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R) (R : V) :
    G.chargedLfp γ m R ≤ (unmask G r).chargedLfp γ' m' R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ' hm'.1
    ((unmask_isSubsolution_chargedLfp_iff G s γ m hadm hm r γ' m' hold hrows).2 h)
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm'.1
      (fun R => G.isProductive_of_addProductions (unmask G r) (fun _ => Sum.inl)
        (fun _ _ _ => rfl) (hadm.productive R))).isSupersolution R

include hadm hm hold hrows hγ' hm' in
/-- **The equality criterion after an addition**: the new from-zero solves equal the old ones
exactly when the new row at every rule gaining a production equals the old solved charge there. Here
`G` is admissible from `s` at the charge `γ`, `m` is a share vector, and `γ'` and `m'` are a
positive charge and a share vector of the skeleton with the restored productions, which agree with
`γ` and `m` at every rule that gains none. -/
theorem unmask_chargedLfp_eq_iff :
    (unmask G r).chargedLfp γ' m' = G.chargedLfp γ m ↔
      ∀ R, Nonempty (r.Del R) →
        (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R = G.chargedLfp γ m R := by
  refine ⟨fun heq R _ => ?_, fun h => funext fun R => le_antisymm
    (unmask_chargedLfp_le_of_forall G s γ m hadm hm r γ' m' hold hrows hγ' hm'
      (fun R hR => (h R hR).le) R)
    (le_unmask_chargedLfp_of_forall G s γ m hadm hm r γ' m' hold hrows hγ' hm'
      (fun R hR => (h R hR).ge) R)⟩
  have := (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm'.1
    (fun R => G.isProductive_of_addProductions (unmask G r) (fun _ => Sum.inl)
        (fun _ _ _ => rfl) (hadm.productive R))).2 R
  rw [heq] at this
  exact this

include hadm hγ' in
/-- **The one-row test at equal shares.** With `G` admissible at `γ`, equal shares on both sides and
a positive new charge: at a rule `R` that gains exactly one production `d` and on whose old
productions the new charge is `γ`, the new row is at most (at least) the old solved charge `Γ̄` of
`R` exactly when the production charge of `d` at `Γ̄` is at most (at least) it. -/
theorem unmask_chargedPhiAtShares_compare_iff_of_equalShares
    (R : V) (d : r.Del R)
    (hone : ∀ d' : r.Del R, d' = d) (hγall : ∀ p : G.Production R, γ' R (Sum.inl p) = γ R p)
    (hm1 : m = G.equalShares) (hm'1 : m' = (unmask G r).equalShares) :
    ((unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R ≤
        G.chargedLfp γ m R ↔
      (unmask G r).prodChargeFun γ' (G.chargedLfp γ m) R (Sum.inr d) ≤
        G.chargedLfp γ m R) ∧
    (G.chargedLfp γ m R ≤
        (unmask G r).chargedPhiAtShares γ' m' (G.chargedLfp γ m) R ↔
      G.chargedLfp γ m R ≤
        (unmask G r).prodChargeFun γ' (G.chargedLfp γ m) R (Sum.inr d)) := by
  have hm : G.IsShareVector m := hm1 ▸ G.isShareVector_equalShares
  let _ := r.delFin R
  set Γ := G.chargedLfp γ m
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos hm.1 hadm.productive
  have ha : 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hadm.charge_pos hm.1 hfix R
  have hnR : G.n R ≠ 0 := G.n_ne_zero R
  set c := (unmask G r).prodChargeFun γ' Γ R (Sum.inr d) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    exact add_pos_of_pos_of_nonneg (hγ' R (.inr d))
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hfix.1 S))
  set S := ∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹ with hSdef
  have hfixR : Γ R = (G.n R : ℝ) / S := by
    have := hfix.2 R
    rw [chargedPhiAtShares, hm1] at this
    rw [← this, hSdef]
    simp [equalShares, unitCharge]
  have hsub1 : Subsingleton (r.Del R) := ⟨fun a b => (hone a).trans (hone b).symm⟩
  have hn' : (unmask G r).n R = G.n R + 1 := by
    change Fintype.card (G.Production R ⊕ r.Del R) = Fintype.card (G.Production R) + 1
    rw [Fintype.card_sum, Fintype.card_eq_one_iff.2 ⟨d, hone⟩]
  have hrowR : (unmask G r).chargedPhiAtShares γ' m' Γ R =
      ((G.n R : ℝ) + 1) / (S + c⁻¹) := by
    rw [chargedPhiAtShares, hn', hm'1]
    push_cast
    congr 1
    change ∑ e : G.Production R ⊕ r.Del R, _ = _
    rw [Fintype.sum_sum_type, Fintype.sum_subsingleton _ d, hSdef, hcdef]
    simp only [equalShares, unitCharge, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    change (γ' R (.inl p) + _)⁻¹ = _
    rw [hγall p]
    rfl
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero hnR
  have hS : 0 < S := by
    rcases lt_or_ge 0 S with hS | hS
    · exact hS
    · have : Γ R ≤ 0 := by rw [hfixR]; exact div_nonpos_of_nonneg_of_nonpos hn.le hS
      linarith
  have hSeq : S = (G.n R : ℝ) / Γ R := by
    rw [hfixR]; field_simp
  have hden : 0 < S + c⁻¹ := add_pos hS (inv_pos.mpr hc)
  have key : Γ R * (S + c⁻¹) = (G.n R : ℝ) + Γ R / c := by
    rw [hSeq]; field_simp
  rw [hrowR]
  constructor
  · rw [div_le_iff₀ hden, key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : 1 ≤ Γ R / c := by linarith
      rwa [le_div_iff₀ hc, one_mul] at this
    · have : 1 ≤ Γ R / c := by rwa [le_div_iff₀ hc, one_mul]
      linarith
  · rw [le_div_iff₀ hden, key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : Γ R / c ≤ 1 := by linarith
      rwa [div_le_iff₀ hc, one_mul] at this
    · have : Γ R / c ≤ 1 := by rwa [div_le_iff₀ hc, one_mul]
      linarith

end ChangeRecord

end PricedGrammars
