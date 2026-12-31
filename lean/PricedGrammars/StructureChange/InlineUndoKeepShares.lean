/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.RecordedInverseData
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# An inlining undone at the keep vector returns the shares and the pricing

An inlining of the production `p` of `R` at its reference to `X` is the lift of the site's
two-node blocks followed by the mask of `p` as one step (`InlineSite.stepA`: the restriction of
the lift along the inline's kept set at the start, which may prune `X`). It is undone by
reinstating `p` and the pruned rules from the mask step's own record
(`ChangeRecord.keptRestrictionRecord`), then masking the lifted productions. Every step has a keep
vector: the inlining's (`InlineSite.keepShares`, read on the mask step along
`InlineSite.stepAIso`), the reinstatement's reading the mask step's share record
(`ChangeRecord.reinstateKeepShares`), and the mask's (`Skeleton.maskKeepShares`). This file shows
that the three keep vectors in turn return the shares `m` one started from, and with them the
pricing.

## Main results

* `Skeleton.InlineSite.inline_undo_keep_pricing` — for a share vector `m` on `G`, admissible
  at `s` under a naming invariant family (so the inline's mask is not refused,
  `InlineSite.not_isMaskRefused_lift_of_isAdmissibleGrammar`), with the mask step's share record
  (`ChangeRecord.keptRestrictionShareRecord`) written at the row of the
  inlining's keep rule (every inherited production at `m`, every lifted production `p[i := x]` at
  `m_p · m_x / n_X`): the three keep vectors are handed on, the last is `m` read along the
  isomorphism `InlineSite.undoSkeletonIso` of the undone inlining with `G`, and along it the
  family's charges, the charts and the from-zero solves at those shares, and the base
  readout, are `G`'s.

## Modeling decisions

* **The recorded row is not a share vector of the lift.** At the inlined rule the recorded row
  sums to `n_R + m_p` over the lift's `n_R + n_X` productions; the reinstatement reads it up to the
  rescaling of each row, and the mask of the lifted productions rescales again. Only positivity of
  the recorded row is used: a per-row factor is invisible to the rescaling
  (`Skeleton.rescaleRows_smul_row`).
* **Pricing coordinates only.** Every object compared is a share vector, a charge, a solved
  charge or the pricing output.

## Scope

The shares `m` are a share vector and `G` is admissible under a naming invariant family. The
shares returned are those of the keep vectors at the share record named above; no other record is
considered, and the law vectors of the three steps are not read.

## Tags

inlining, record, keep vector, mask, reinstatement, pricing transport
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

open _root_.PricedGrammars.BlockLift ChangeRecord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- At positive shares `m` the row recorded for an inlining, `m` on every inherited production and
`m_p · m_x / n_X` on the lifted production `p[i := x]`, is positive. -/
private theorem recordedRow_pos {G : Skeleton V} (ι : G.InlineSite) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (R : V) (e : (liftGraph G ι.blocks).Production R) :
    0 < Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e := by
  rcases e with q | β
  · exact hm R q
  · have hn : (0 : ℝ) < G.n ι.target := by exact_mod_cast G.n_pos ι.target
    exact div_pos (Fragment.nodeProd_pos hm β.1) hn

/-- **The reinstatement at KEEP of the inlining's keep vector**: at positive shares `m`, when the
inline's mask is not refused, reinstating from the mask step's share record written at the row
of the inlining's keep rule, and reading the inlining's keep vector, gives that row, read along the
restoring bijection, with each row rescaled to its production count. -/
private theorem reinstateKeepShares_pullProdFun_keepShares {G : Skeleton V} (ι : G.InlineSite)
    (s : V) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (H : ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s) :
    reinstateKeepShares ((liftGraph G ι.blocks).restrictToKept ι.keptSet s (ι.keptGenA H))
        (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s (ι.keptGenA H))
        (keptRestrictionShareRecord (liftGraph G ι.blocks) ι.keptSet s (ι.keptGenA H)
          fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e)
        ((ι.stepAIso s H).pullProdFun (ι.keepShares s m)) =
      (reinstate ((liftGraph G ι.blocks).restrictToKept ι.keptSet s (ι.keptGenA H))
        (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s (ι.keptGenA H))).rescaleRows
        fun x e => Sum.elim
          (m (keptRestoredRule (liftGraph G ι.blocks) ι.keptSet s (ι.keptGenA H) x))
          (fun β => β.1.nodeProd m / G.n ι.target)
          (reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s (ι.keptGenA H)
            x e) := by
  set hs := ι.keptGenA H
  set L := liftGraph G ι.blocks
  set F : L.ProdFun := fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e
  set m₁ : (L.restrictToKept ι.keptSet s hs).ProdFun := (ι.stepAIso s H).pullProdFun
    (ι.keepShares s m)
  have hF : ∀ R e, 0 < F R e := recordedRow_pos ι hm
  have hpre : ∀ R (q : ι.graph.Production R), ι.keepPreShares m R q = F R q.1 := by
    intro R q
    obtain ⟨q | β, hq⟩ := q <;> rfl
  unfold reinstateKeepShares unmaskKeepShares
  congr 1
  funext x e
  rcases x with R | R <;> rcases e with q | d
  · have ht : 0 < ∑ q' : (L.restrictToKept ι.keptSet s hs).Production R, F R.1 q'.1 :=
      Finset.sum_pos (fun q' _ => hF _ q'.1) ⟨q, Finset.mem_univ _⟩
    have hk : (0 : ℝ) < ((ι.graph).precondition s).n ((ι.stepAIso s H).ruleEquiv R) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(ι.stepAIso s H).productionEquiv R q⟩
    have hS : 0 < ∑ q' : (L.maskSub ι.keptSet).Production R.1, ι.keepPreShares m R.1 q' :=
      Finset.sum_pos (fun q' _ => ι.keepPreShares_pos hm R.1 q')
        ⟨(ι.stepAIso s H).productionEquiv R q, Finset.mem_univ _⟩
    change m₁ R q * (∑ q' : (L.restrictToKept ι.keptSet s hs).Production R, F R.1 q'.1) /
        ∑ q' : (L.restrictToKept ι.keptSet s hs).Production R, m₁ R q' = F R.1 q.1
    exact mul_sum_div_sum_of_eq_smul (div_pos hk hS).ne' ht.ne'
      (fun j => by
        change ((ι.graph.precondition s).n ((ι.stepAIso s H).ruleEquiv R) : ℝ) *
            ι.keepPreShares m R.1 ((ι.stepAIso s H).productionEquiv R j) /
            ∑ q' : (L.maskSub ι.keptSet).Production R.1, ι.keepPreShares m R.1 q' = _
        rw [mul_div_right_comm]
        exact congrArg _ (hpre R.1 _)) q
  · rfl
  · have ht : 0 < ∑ q' : L.Production R.1, F R.1 q' :=
      Finset.sum_pos (fun q' _ => hF _ q') ⟨q, Finset.mem_univ _⟩
    change F R.1 q * (∑ q' : L.Production R.1, F R.1 q') /
        ∑ q' : L.Production R.1, F R.1 q' = F R.1 q
    exact mul_sum_div_sum_of_eq_smul one_ne_zero ht.ne' (fun j => (one_mul _).symm) q
  · exact d.elim

/-- **An inlining at KEEP, undone at KEEP, returns the shares and the pricing.** The inlining's keep
vector read on the mask step (`InlineSite.stepAIso`), the reinstatement of the inlined production
and the pruned rules reading the mask step's share record written at the row of the inlining's keep
rule, and the mask of the lifted productions hand on shares whose last is `m` along the isomorphism
of the undone inlining with `G`; along it the family's charges, the charts and the from-zero solves
at those shares and the base readout are `G`'s. The inline's mask is not refused on an admissible
`G` (`not_isMaskRefused_lift_of_isAdmissibleGrammar`). Here `m` is a share vector of `G`, the family
is naming invariant, and `G` is admissible at its start and the family's charge. -/
theorem inline_undo_keep_pricing (G : Skeleton V) (s : V) (m : G.ProdFun)
    (hm : G.IsShareVector m) (ι : G.InlineSite) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : (ι.stepA s (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)).ProdFun)
      (m₂ : (ChangeRecord.reinstate
        ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))
        (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))).ProdFun)
      (m₃ : (undoGraph G s ι
        (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).ProdFun),
      handOn ((ι.stepAIso s (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)).pullShareRules
          (ι.shareRules s ((𝓕.family _).charge (ι.graph.precondition s))
            ((𝓕.family V).charge G) m)) .keep = some m₁ ∧
      handOn (ChangeRecord.reinstateShareRules
          ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))
          (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))
          (keptRestrictionShareRecord (liftGraph G ι.blocks) ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))
            fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e) m₁) .keep =
        some m₂ ∧
      handOn ((ChangeRecord.reinstate
          ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))
          (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))).maskShareRules
          ⟨ι.undoFamilyA s (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)),
            isKeptSet_undoMask G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))⟩
          ((𝓕.family _).charge (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))))
          ((𝓕.family _).charge (ChangeRecord.reinstate
            ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))
            (keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))))
          m₂) .keep = some m₃ ∧
      ∃ e : (undoGraph G s ι
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).SkeletonIso G
          (Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) s,
        (∀ x (p : (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
          (⟨keptRestoredRule (liftGraph G ι.blocks) ι.keptSet s
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x,
              reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x p.1⟩ :
              Σ R, (liftGraph G ι.blocks).Production R) =
            ⟨e.ruleEquiv x, (Sum.inl (e.productionEquiv x p) :
              (liftGraph G ι.blocks).Production (e.ruleEquiv x))⟩) ∧
        (∀ x (p : (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
          m₃ x p = m (e.ruleEquiv x) (e.productionEquiv x p) ∧
          (𝓕.family _).charge (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))) x p =
            (𝓕.family V).charge G (e.ruleEquiv x) (e.productionEquiv x p) ∧
          (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
              hadm))).chart ((𝓕.family _).charge (undoGraph G s ι
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) m₃ x p =
            G.chart ((𝓕.family V).charge G) m (e.ruleEquiv x) (e.productionEquiv x p)) ∧
        (∀ x,
          (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
              hadm))).chargedLfp ((𝓕.family _).charge (undoGraph G s ι
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) m₃ x =
            G.chargedLfp ((𝓕.family V).charge G) m (e.ruleEquiv x)) ∧
        ((∀ x,
            (PricingReadout.familyReadout (𝓕.family _) (undoGraph G s ι
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
                  hadm)))).solvedCharge x =
              (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (e.ruleEquiv x)) ∧
          ∀ x (p : (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
            PricingReadout.familyBaseRows (𝓕.family _) (undoGraph G s ι
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))) x p =
              PricingReadout.familyBaseRows (𝓕.family V) G (e.ruleEquiv x) (e.productionEquiv x p))
                  := by
  set H := ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm
  set hs := ι.keptGenA H
  set L := liftGraph G ι.blocks
  set F : L.ProdFun := fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e
  set e := undoSkeletonIso G s ι hs
  set m₁ : (L.restrictToKept ι.keptSet s hs).ProdFun := (ι.stepAIso s H).pullProdFun
    (ι.keepShares s m)
  have hF : ∀ R e, 0 < F R e := recordedRow_pos ι hm.1
  have hm₂ := reinstateKeepShares_pullProdFun_keepShares ι s hm.1 H
  have hmatch : ∀ x (p : (undoGraph G s ι hs).Production x),
      (⟨keptRestoredRule L ι.keptSet s hs x, reinstateKeptRestrictionEquiv L ι.keptSet s hs x p.1⟩ :
          Σ R, L.Production R) =
        ⟨e.ruleEquiv x, (Sum.inl (e.productionEquiv x p) : L.Production (e.ruleEquiv x))⟩ :=
    fun _ _ => Sigma.ext rfl (heq_of_eq (Sum.inl_getLeft _ _).symm)
  have hm₃ : (reinstate (L.restrictToKept ι.keptSet s hs)
      (keptRestrictionRecord L ι.keptSet s hs)).maskKeepShares
      ⟨ι.undoFamilyA s hs, isKeptSet_undoMask G s ι hs⟩
      (reinstateKeepShares (L.restrictToKept ι.keptSet s hs)
        (keptRestrictionRecord L ι.keptSet s hs) (keptRestrictionShareRecord L ι.keptSet s hs F)
        m₁) =
      fun x p => m (e.ruleEquiv x) (e.productionEquiv x p) := by
    rw [hm₂]
    have hne : ∀ x, Nonempty ((reinstate (L.restrictToKept ι.keptSet s hs)
        (keptRestrictionRecord L ι.keptSet s hs)).Production x) := fun x => by
      have hG : Nonempty (G.Production (e.ruleEquiv x)) :=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero _))
      exact ⟨((e.productionEquiv x).symm hG.some).1⟩
    have hc : ∀ x, ((reinstate (L.restrictToKept ι.keptSet s hs)
        (keptRestrictionRecord L ι.keptSet s hs)).n x : ℝ) /
        ∑ e', F (keptRestoredRule L ι.keptSet s hs x)
          (reinstateKeptRestrictionEquiv L ι.keptSet s hs x e') ≠ 0 := fun x => by
      obtain ⟨q⟩ := hne x
      exact (div_pos (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩)
        (Finset.sum_pos (fun _ _ => hF _ _) ⟨q, Finset.mem_univ _⟩)).ne'
    unfold maskKeepShares
    calc _ = (undoGraph G s ι hs).rescaleRows fun x p =>
          (((reinstate (L.restrictToKept ι.keptSet s hs)
            (keptRestrictionRecord L ι.keptSet s hs)).n x : ℝ) /
            ∑ e', F (keptRestoredRule L ι.keptSet s hs x)
              (reinstateKeptRestrictionEquiv L ι.keptSet s hs x e')) *
            F (keptRestoredRule L ι.keptSet s hs x)
              (reinstateKeptRestrictionEquiv L ι.keptSet s hs x p.1) := by
          congr 1
          funext x p
          exact mul_div_right_comm _ _ _
      _ = (undoGraph G s ι hs).rescaleRows fun x p =>
          F (keptRestoredRule L ι.keptSet s hs x)
            (reinstateKeptRestrictionEquiv L ι.keptSet s hs x p.1) :=
          rescaleRows_smul_row _ hc
      _ = (undoGraph G s ι hs).rescaleRows fun x p =>
            m (e.ruleEquiv x) (e.productionEquiv x p) :=
          congrArg _ (funext fun x => funext fun p =>
            congrArg (fun σ : Σ R, L.Production R => F σ.1 σ.2) (hmatch x p))
      _ = _ := rescaleRows_of_isShareVector (e.isShareVector_comp hm)
  obtain ⟨hch, -, hbase⟩ := e.familyPricing_of_target 𝓕 h𝓕 hadm.productive
  obtain ⟨hsw, hchart⟩ := e.chargedLfp_chart_eq
    (γ := (𝓕.family _).charge (undoGraph G s ι hs))
    (m := (reinstate (L.restrictToKept ι.keptSet s hs)
      (keptRestrictionRecord L ι.keptSet s hs)).maskKeepShares
      ⟨ι.undoFamilyA s hs, isKeptSet_undoMask G s ι hs⟩
      (reinstateKeepShares (L.restrictToKept ι.keptSet s hs)
        (keptRestrictionRecord L ι.keptSet s hs) (keptRestrictionShareRecord L ι.keptSet s hs F)
        m₁))
    (γ' := (𝓕.family V).charge G) (m' := m)
    (fun x p => (hch x p).1.symm) (fun x p => (congrFun (congrFun hm₃ x) p).symm)
  exact ⟨m₁, _, _, handOn_keep_some _ rfl, handOn_keep_some _ rfl,
    handOn_keep_some _ rfl, e, hmatch,
    fun x p => ⟨congrFun (congrFun hm₃ x) p, (hch x p).1, (hchart x p).symm⟩,
    fun x => (hsw x).symm, hbase⟩

end InlineSite

end Skeleton

end PricedGrammars
