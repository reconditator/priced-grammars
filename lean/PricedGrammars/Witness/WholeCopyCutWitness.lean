/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.Refinement
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.RecordedChangeInstances
import PricedGrammars.StructureChange.RefinementCarriedCharge

/-!
# Copies made whole agree on the full arm and not on the cut arm

The grammar `s → ⟨A⟩`, `A → ⟨A⟩ | a` (`WholeCopyCutWitness.skeleton`, on `Bool`: `false` is `s`,
`true` is `A`) has `A` copied whole into `A₀ → ⟨A₁⟩ | a` (the copy the occurrence in `s` goes to)
and `A₁ → ⟨A₁⟩ | a` (`WholeCopyCutWitness.copied`, the duplication `Skeleton.duplicate`, presented
as a refinement by `WholeCopyCutWitness.refinement`). At every positive charge `γ` of the skeleton
both grammars are admissible, the copied one at the charge carried along forgetting
(`Coarsening.pullProdFun`). Take a share vector of the copied grammar that gives `A₀` and `A₁` the
same row `(m_p, m_a)`. On the full arm the copies agree
(`Skeleton.agreesAt_duplicate_repricedOutput`). On the cut skeleton `A₀`'s reference to `A₁`
leaves its component and is cut, while `A₁`'s reference to itself stays, so the cut pricing
output is `∝ (m_p/γ_p, m_a/γ_a)` at `A₀` and `∝ (m_p/(γ_p + Γ̄), m_a/γ_a)` at `A₁`, with
`Γ̄ > 0` the solved charge of the cut pricing at `A₁`: the copies disagree. In particular the
refined shares of a share vector `m` of the skeleton (`Coarsening.tiedShareLift`, `m` itself at
both copies) do not price, on the cut arm, to the uniform refinement (`Coarsening.spreadRows`) of
the cut pricing output of `m`.

## Main definitions

* `WholeCopyCutWitness.skeleton`, `featOut`, `featSelf` — the grammar and the copy each
  occurrence of `A` is sent to.
* `WholeCopyCutWitness.copied`, `refinement` — the copied grammar and the copying as a refinement.

## Main results

* `WholeCopyCutWitness.skeleton_isAdmissibleGrammar`, `copied_isAdmissibleGrammar` — both grammars
  are admissible at every positive charge.
* `WholeCopyCutWitness.cut_mult_inr_false`, `cut_mult_inr_true` — on the cut skeleton `A₀` is
  childless and `A₁` keeps its reference to itself.
* `WholeCopyCutWitness.cut_repricedOutput_ne` — at a positive charge reading the same at both
  copies and a share vector with the same row at both copies, the cut pricing outputs at `A₀` and
  `A₁` differ on some production.
* `WholeCopyCutWitness.not_agreesAt_cut` — hence the copies do not agree on the cut arm at the
  carried charge.
* `WholeCopyCutWitness.copies_cut_witness` — admissibility, gatedness on both arms, agreement on
  the full arm and disagreement on the cut arm, in one statement.
* `WholeCopyCutWitness.tied_cut_witness` — the refined shares are gated closed on the cut
  skeleton of the copied grammar but their cut pricing output at the carried charge is not the
  uniform refinement of the cut pricing output of `m`.

## Modeling decisions

* **The witness is a witness grammar.** The skeleton is written as a literal table on `Bool`;
  the copying is the library's `Skeleton.duplicate` with constant occurrence assignments, so its
  rule alphabet is `SplitGrammar.SplitRule Bool true Bool` (`Sum.inr false` is `A₀`,
  `Sum.inr true` is `A₁`) and its refinement is `Skeleton.duplicationRefinement`.
* **The pricing output is read, not formed.** The cut pricing output of a share vector is the
  pricing output of the cut skeleton at the from-zero solves; the disagreement is read
  off the two rows through the nonnegative fixed point and its positivity. No row is edited.
* **Positivity.** A share vector is strictly positive, so it is gated closed on either arm and both
  of its entries enter each row; the positivity of `m_p` and of `Γ̄` is what separates the rows.

## Scope

One concrete grammar, a witness grammar. A mixture of the copies' rows of shares can have a support
that is not productive, on either arm, when the shares of the copied grammar are closed and not
strictly positive (`WholeCopyCutWitness.not_isGatedClosedShare_copyMixture`). The two statements on
the arms show that agreement of copies made whole, which holds on the full arm for every grammar
(`Skeleton.agreesAt_duplicate_repricedOutput`, for a copied rule other than the start), fails on the
cut arm, and that the refined shares' closed form at the carried charge does not price to the
uniform refinement there. It is stated for share vectors (strictly positive); closed share vectors
with `m_p = 0` are not covered here. It bounds nothing in general.

## Tags

witness, refinement, copies made whole, cut skeleton, refined shares
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace WholeCopyCutWitness

open Skeleton GrammarCoarsening SplitGrammar

/-- The witness skeleton `s → ⟨A⟩`, `A → ⟨A⟩ | a` on `Bool` (`false` is `s`, `true` is `A`; the one
production of `s` is `()`, production `false` of `A` is `⟨A⟩` and production `true` is `a`). -/
def skeleton : Skeleton Bool where
  Production b := Bool.rec (motive := fun _ => Type) Unit Bool b
  eFin b := Bool.rec (motive := fun b => Fintype (Bool.rec (motive := fun _ => Type) Unit Bool b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b
  nonempty R := by cases R <;> infer_instance
  mult b := Bool.rec
    (motive := fun b => Bool.rec (motive := fun _ => Type) Unit Bool b → Bool → ℕ)
    (fun _ c => Bool.rec (motive := fun _ => ℕ) 0 1 c)
    (fun p c => Bool.rec (motive := fun _ => ℕ) 0 (Bool.rec (motive := fun _ => ℕ) 1 0 p) c) b
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The copy an occurrence of `A` outside `A` in the witness skeleton is sent to: the occurrence in
`s` goes to `A₀` (`false`). -/
def featOut : ∀ (R : Bool) (p : skeleton.Production R),
    (Σ S : Bool, Fin (skeleton.mult R p S)) → Bool := fun _ _ _ => false

/-- The copy an occurrence of `A` inside a copy of `A` of the witness skeleton is sent to: always
`A₁` (`true`). -/
def featSelf : ∀ p : skeleton.Production true,
    (Σ S : Bool, Fin (skeleton.mult true p S)) → Bool → Bool := fun _ _ _ => true

/-- The copied grammar `s → ⟨A₀⟩`, `A₀ → ⟨A₁⟩ | a`, `A₁ → ⟨A₁⟩ | a` (the copies are
`Sum.inr false` = `A₀` and `Sum.inr true` = `A₁`). -/
noncomputable abbrev copied : Skeleton (SplitRule Bool true Bool) :=
  skeleton.duplicate true Bool featOut featSelf

/-- `A` copied whole into `A₀`, `A₁`, as a refinement of the witness skeleton (the start is not
copied). -/
noncomputable abbrev refinement :
    Refinement copied (dupStart true Bool Bool.false_ne_true) skeleton false :=
  skeleton.duplicationRefinement true featOut featSelf Bool.false_ne_true

/-! ### The skeleton -/

/-- `A` derives a terminal in the witness skeleton. -/
theorem skeleton_isProductive_true : skeleton.IsProductive true :=
  .step (show skeleton.Production true from true) fun S hS => by
    cases S <;> exact absurd rfl hS

/-- The witness skeleton is productive. -/
theorem skeleton_productive : skeleton.Productive := by
  intro b
  cases b
  · refine .step (show skeleton.Production false from ()) fun S hS => ?_
    cases S
    · exact absurd rfl hS
    · exact skeleton_isProductive_true
  · exact skeleton_isProductive_true

/-- Every rule of the witness skeleton is reached from `s`. -/
theorem skeleton_isPreconditioned : skeleton.IsPreconditioned false := by
  intro b
  cases b
  · exact .refl
  · exact CountFlow.UsedReaches.refl.step (show skeleton.Production false from ()) trivial
      (by decide)

/-- The witness skeleton is admissible at every positive charge. -/
theorem skeleton_isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar false γ :=
  ⟨skeleton_isPreconditioned, skeleton_productive, fun R _ p => hγ R p⟩

/-! ### The copied grammar -/

/-- The copied grammar is productive. -/
theorem copied_productive : copied.Productive :=
  duplicate_productive skeleton _ Bool featOut featSelf
    skeleton_productive

/-- In the copied grammar a production of a copy references only `A₁`. -/
theorem copied_mult_inr_eq_zero (j : Bool) (p : skeleton.Production true)
    {S' : SplitRule Bool true Bool} (hS' : S' ≠ Sum.inr true) :
    copied.mult (Sum.inr j) p S' = 0 := by
  dsimp only [copied, duplicate]
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun x => hS' ?_⟩
  obtain ⟨⟨S, k⟩, hx⟩ := x
  rw [← hx]
  cases S
  · exact k.elim0
  · rfl

/-- In the copied grammar a production of a copy references `A₁` as often as the production of `A`
references `A`. -/
theorem copied_mult_inr_true (j : Bool) (p : skeleton.Production true) :
    copied.mult (Sum.inr j) p (Sum.inr true) = skeleton.mult true p true := by
  have h := sum_duplicate_mult_copies skeleton true featOut featSelf (Sum.inr j) p
  rw [Fintype.sum_bool, copied_mult_inr_eq_zero j p (S' := Sum.inr false) (by simp),
    add_zero] at h
  exact h

/-- Every rule of the copied grammar is reached from its start. -/
theorem copied_isPreconditioned :
    copied.IsPreconditioned (dupStart true Bool Bool.false_ne_true) := by
  have h0 : copied.Reach (dupStart true Bool Bool.false_ne_true) (Sum.inr false) := by
    refine CountFlow.UsedReaches.refl.step (show skeleton.Production false from ()) trivial ?_
    dsimp only [copied, duplicate]
    exact (Fintype.card_pos_iff.mpr ⟨⟨⟨true, ⟨0, Nat.one_pos⟩⟩, rfl⟩⟩).ne'
  have h1 : copied.Reach (dupStart true Bool Bool.false_ne_true) (Sum.inr true) :=
    h0.step (show skeleton.Production true from false) trivial (by
      rw [copied_mult_inr_true]; decide)
  rintro (⟨v, hv⟩ | j)
  · cases v
    · exact .refl
    · exact absurd rfl hv
  · cases j
    · exact h0
    · exact h1

/-- The copied grammar is admissible at every positive charge. -/
theorem copied_isAdmissibleGrammar {γ' : copied.ProdFun} (hγ' : copied.IsPositiveCharge γ') :
    copied.IsAdmissibleGrammar (dupStart true Bool Bool.false_ne_true) γ' :=
  ⟨copied_isPreconditioned, copied_productive,
    fun R _ p => hγ' R p⟩

/-- From `A₁` the copied grammar reaches only `A₁`. -/
theorem eq_of_copied_reach_inr_true {S' : SplitRule Bool true Bool}
    (h : copied.Reach (Sum.inr true) S') : S' = Sum.inr true := by
  induction h with
  | refl => rfl
  | step _ q _ hm ih =>
    subst ih
    by_contra hne
    exact hm (copied_mult_inr_eq_zero true q hne)

/-- `A₁` is not in the component of `A₀` in the copied grammar. -/
theorem inr_true_not_mem_component :
    (Sum.inr true : SplitRule Bool true Bool) ∉ Condensation.component copied (Sum.inr false) :=
  fun h => absurd (eq_of_copied_reach_inr_true
    ((Condensation.mem_component_iff_reach_and_reach copied).1 h).2) (by simp)

/-- **On the cut skeleton of the copied grammar `A₀` is childless**: its reference to `A₁` leaves
its component. -/
theorem cut_mult_inr_false (p : skeleton.Production true) (S' : SplitRule Bool true Bool) :
    (((copied.cutIf true).mult (Sum.inr false) p S' : ℕ) : ℝ) = 0 := by
  refine (cutIf_true_mult_cast copied (T := Sum.inr false) p S').trans ?_
  split_ifs with h
  · by_cases hS : S' = Sum.inr true
    · subst hS
      exact absurd h inr_true_not_mem_component
    · rw [copied_mult_inr_eq_zero false p hS, Nat.cast_zero]
  · rfl

/-- **On the cut skeleton of the copied grammar `A₁` keeps its reference to itself.** -/
theorem cut_mult_inr_true (p : skeleton.Production true) (S' : SplitRule Bool true Bool) :
    (((copied.cutIf true).mult (Sum.inr true) p S' : ℕ) : ℝ) =
      if S' = Sum.inr true then (skeleton.mult true p true : ℝ) else 0 := by
  refine (cutIf_true_mult_cast copied (T := Sum.inr true) p S').trans ?_
  by_cases hS : S' = Sum.inr true
  · subst hS
    rw [if_pos (Condensation.mem_component_self copied _), if_pos rfl, copied_mult_inr_true]
  · rw [if_neg hS, copied_mult_inr_eq_zero true p hS, Nat.cast_zero, ite_self]

/-- **The copies disagree on the cut arm**: at a positive charge of the copied grammar that
reads the same at both copies, and a share vector carrying the same row at both copies, the cut
pricing output differs at `A₀` and `A₁` on some production. -/
theorem cut_repricedOutput_ne {γ' : copied.ProdFun} (hγ' : copied.IsPositiveCharge γ')
    (hγrow : ∀ (j j' : Bool) (p : skeleton.Production true),
      γ' (Sum.inr j) p = γ' (Sum.inr j') p)
    {m' : copied.ProdFun} (hm' : copied.IsShareVector m')
    (hrow : ∀ (j j' : Bool) (p : skeleton.Production true),
      m' (Sum.inr j) p = m' (Sum.inr j') p) :
    ∃ p : skeleton.Production true, (copied.cutIf true).repricedOutput γ' m' (Sum.inr false) p ≠
      (copied.cutIf true).repricedOutput γ' m' (Sum.inr true) p := by
  have hadm := copied_isAdmissibleGrammar hγ'
  have hgate : (copied.cutIf true).IsGatedClosedShare m' :=
    IsGatedClosedShare.of_pos (cutIf_productive copied true copied_productive) hm'.1 hm'.2
  have hγH : (copied.cutIf true).IsPositiveCharge γ' := fun R p => hγ' R p
  have hcl : (copied.cutIf true).IsClosedShare m' := ⟨hgate.nonneg, hgate.share⟩
  have hfix := (copied.cutIf true).isNonnegFixedPoint_chargedLfp_of_isClosedShare
    γ' hγH m' hcl hgate.productive
  have hpos := chargedLfp_pos_of_fixedPoint hγH hcl hfix
  have hQ : (copied.cutIf true).repricedOutput γ' m' =
      (copied.cutIf true).pricingOutput γ' m' ((copied.cutIf true).chargedLfp γ' m') :=
    ((copied.cutIf true).repricedOutput_eq γ' m').trans
      ((copied.cutIf true).chart_eq γ' m')
  set Γ := (copied.cutIf true).chargedLfp γ' m' with hΓ
  have hc0 : ∀ p : skeleton.Production true,
      (copied.cutIf true).prodCharge γ' Γ (R := Sum.inr false) p = γ' (Sum.inr false) p := by
    intro p
    simp only [prodCharge]
    rw [Finset.sum_eq_zero fun S _ => by rw [cut_mult_inr_false p S, zero_mul],
      add_zero]
  have hc1 : ∀ p : skeleton.Production true,
      (copied.cutIf true).prodCharge γ' Γ (R := Sum.inr true) p =
        γ' (Sum.inr true) p + (skeleton.mult true p true : ℝ) * Γ (Sum.inr true) := by
    intro p
    simp only [prodCharge]
    rw [Finset.sum_eq_single (Sum.inr true) (fun S _ hS => by
      rw [cut_mult_inr_true p S, if_neg hS, zero_mul]) (by simp), cut_mult_inr_true p,
      if_pos rfl]
  by_contra hall
  push Not at hall
  have hN : (0 : ℝ) < (copied.cutIf true).n (Sum.inr false) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(true : skeleton.Production true)⟩)
  have key : ∀ p : skeleton.Production true,
      m' (Sum.inr false) p * Γ (Sum.inr false) /
          (((copied.cutIf true).n (Sum.inr false) : ℝ) * γ' (Sum.inr false) p) =
        m' (Sum.inr false) p * Γ (Sum.inr true) /
          (((copied.cutIf true).n (Sum.inr false) : ℝ) *
            (γ' (Sum.inr false) p + (skeleton.mult true p true : ℝ) * Γ (Sum.inr true))) := by
    intro p
    have h := hall p
    rw [hQ] at h
    have h0 := congrArg (fun c => m' (Sum.inr false) p * Γ (Sum.inr false) /
      (((copied.cutIf true).n (Sum.inr false) : ℝ) * c)) (hc0 p)
    have h1 := congrArg (fun c => m' (Sum.inr true) p * Γ (Sum.inr true) /
      (((copied.cutIf true).n (Sum.inr true) : ℝ) * c)) (hc1 p)
    beta_reduce at h0 h1
    have hz : m' (Sum.inr true) p * Γ (Sum.inr true) /
          (((copied.cutIf true).n (Sum.inr true) : ℝ) *
            (γ' (Sum.inr true) p + (skeleton.mult true p true : ℝ) * Γ (Sum.inr true))) =
        m' (Sum.inr false) p * Γ (Sum.inr true) /
          (((copied.cutIf true).n (Sum.inr false) : ℝ) *
            (γ' (Sum.inr false) p + (skeleton.mult true p true : ℝ) * Γ (Sum.inr true))) := by
      rw [hrow true false p, hγrow true false p]
      rfl
    exact h0.symm.trans (h.trans (h1.trans hz))
  have ht := key true
  have hf := key false
  have e0 : ((skeleton.mult true true true : ℕ) : ℝ) = 0 := by
    rw [show skeleton.mult true true true = 0 from rfl, Nat.cast_zero]
  have e1 : ((skeleton.mult true false true : ℕ) : ℝ) = 1 := by
    rw [show skeleton.mult true false true = 1 from rfl, Nat.cast_one]
  rw [e0] at ht
  rw [e1] at hf
  have ha := hm'.1 (Sum.inr false) true
  have hb := hm'.1 (Sum.inr false) false
  have hga := hγ' (Sum.inr false) true
  have hgp := hγ' (Sum.inr false) false
  have h0 := hpos (Sum.inr false)
  have h1 := hpos (Sum.inr true)
  rw [zero_mul, add_zero, div_eq_div_iff (by positivity) (by positivity)] at ht
  rw [one_mul, div_eq_div_iff (by positivity) (by positivity)] at hf
  have h01 : Γ (Sum.inr false) = Γ (Sum.inr true) := by
    have h' := mul_right_cancel₀ (by positivity) ht
    exact mul_left_cancel₀ ha.ne' h'
  rw [h01] at hf
  nlinarith [mul_pos (mul_pos hb h1) (mul_pos hN h1)]

/-- Along `refinement`, the copying of `A` into `A₀`, `A₁`, a fiber total reads the function itself:
the production maps are the identity. -/
theorem fiberTotal_refinement (f : copied.ProdFun) (R' : SplitRule Bool true Bool)
    (p : copied.Production R') : refinement.fiberTotal f R' p = f R' p := by
  classical
  rw [Coarsening.fiberTotal_apply, Coarsening.fiberCount_eq]
  exact Finset.sum_eq_single_of_mem p (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    fun q hq hqp => absurd (Finset.mem_filter.1 hq).2 hqp

/-- **The copies disagree on the cut arm**, read through the refinement: at the charge carried along
forgetting, for a share vector giving both copies the same row, the copies of `A` do not agree on
the fibre totals of the cut pricing output. Here `γ` is a positive charge. -/
theorem not_agreesAt_cut {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    {m' : copied.ProdFun} (hm' : copied.IsShareVector m')
    (hrow : ∀ (j j' : Bool) (p : skeleton.Production true),
      m' (Sum.inr j) p = m' (Sum.inr j') p) :
    ¬ refinement.AgreesAt (refinement.fiberTotal
      ((copied.cutIf true).repricedOutput (refinement.pullProdFun γ) m')) true := by
  intro h
  obtain ⟨p, hp⟩ := cut_repricedOutput_ne (refinement.isPositiveCharge_pullProdFun hγ)
    (fun _ _ _ => rfl) hm' hrow
  apply hp
  have h' := h (Sum.inr false) (Sum.inr true) p p rfl rfl
  exact (fiberTotal_refinement _ (Sum.inr false) p).symm.trans
    (h'.trans (fiberTotal_refinement _ (Sum.inr true) p))

/-- **On the witness, copies made whole agree on the full arm and not on the cut arm.** For every
positive charge `γ` of the witness skeleton both grammars are admissible (the copied one at the
charge carried along forgetting), and every share vector of the copied grammar giving `A₀` and `A₁`
the same row is gated closed on both arms; its copies agree on the full arm and do not agree on the
cut arm. -/
theorem copies_cut_witness :
    ∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      skeleton.IsAdmissibleGrammar false γ ∧
      copied.IsAdmissibleGrammar (dupStart true Bool Bool.false_ne_true)
        (refinement.pullProdFun γ) ∧
      ∀ m' : copied.ProdFun, copied.IsShareVector m' →
        (∀ (j j' : Bool) (p : skeleton.Production true),
          m' (Sum.inr j) p = m' (Sum.inr j') p) →
        copied.IsGatedClosedShare m' ∧
        (copied.cutIf true).IsGatedClosedShare m' ∧
        refinement.AgreesAt (refinement.fiberTotal
          (copied.repricedOutput (refinement.pullProdFun γ) m')) true ∧
        ¬ refinement.AgreesAt (refinement.fiberTotal
          ((copied.cutIf true).repricedOutput (refinement.pullProdFun γ) m')) true :=
  fun γ hγ => ⟨skeleton_isAdmissibleGrammar hγ,
    copied_isAdmissibleGrammar (refinement.isPositiveCharge_pullProdFun hγ),
    fun _ hm' hrow => ⟨IsGatedClosedShare.of_pos copied_productive hm'.1 hm'.2,
      IsGatedClosedShare.of_pos (cutIf_productive copied true copied_productive) hm'.1
        hm'.2,
      agreesAt_duplicate_repricedOutput skeleton false true featOut featSelf Bool.false_ne_true γ
        hrow true,
      not_agreesAt_cut hγ hm' hrow⟩⟩

/-- **The refined shares do not price to the uniform refinement on the cut arm.** For every positive
charge `γ` of the witness skeleton and every share vector `m` of it, `m` is gated closed on the cut
skeleton and its refined shares (`Coarsening.tiedShareLift`, here `m` at both copies) are gated
closed on the cut skeleton of the copied grammar, but at the charge carried along forgetting their
cut pricing output is not the uniform refinement (`Coarsening.spreadRows`) of the cut pricing output
of `m`. -/
theorem tied_cut_witness :
    ∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∀ m : skeleton.ProdFun, skeleton.IsShareVector m →
        (skeleton.cutIf true).IsGatedClosedShare m ∧
        (copied.cutIf true).IsGatedClosedShare (refinement.tiedShareLift m) ∧
        (copied.cutIf true).repricedOutput (refinement.pullProdFun γ)
            (refinement.tiedShareLift m) ≠
          refinement.spreadRows ((skeleton.cutIf true).repricedOutput γ m) := by
  intro γ hγ m hm
  have hsv := refinement.isShareVector_tiedShareLift refinement.emap_surjective hm
  refine ⟨IsGatedClosedShare.of_pos (cutIf_productive skeleton true skeleton_productive) hm.1
      hm.2, IsGatedClosedShare.of_pos (cutIf_productive copied true copied_productive)
      hsv.1 hsv.2, fun heq => not_agreesAt_cut hγ hsv (fun _ _ _ => rfl) ?_⟩
  rw [heq]
  exact refinement.agreesAt_fiberTotal_spreadRows _ true

/-! ### A mixture whose support is not productive -/

/-- The closed share vector of the copied grammar that keeps `⟨A₁⟩` at `A₀` and `a` at `A₁`. -/
def crossedShares : copied.ProdFun
  | .inl _ => fun _ => 1
  | .inr j => fun p => if (show Bool from p) = j then 2 else 0

/-- The mixing weights that take the row of `A₀` and none of `A₁`. -/
def firstCopyWeight : SplitRule Bool true Bool → ℝ
  | .inl _ => 1
  | .inr j => if j then 0 else 1

/-- The shares `crossedShares` sum to the production count at every rule of the copied grammar. -/
theorem isShareNormalized_crossedShares : copied.IsShareNormalized crossedShares := by
  rintro (⟨v, hv⟩ | j)
  · cases v
    · change ∑ _p : Unit, (1 : ℝ) = ((Fintype.card Unit : ℕ) : ℝ)
      simp
    · exact absurd rfl hv
  · change ∑ p : Bool, (if p = j then (2 : ℝ) else 0) = ((Fintype.card Bool : ℕ) : ℝ)
    simp

/-- **`crossedShares` of the copied grammar is gated on either arm**: `A₁` derives `a`, `A₀` derives
through `A₁` (on the cut arm its reference is deleted), and the start through `A₀`. -/
theorem isGatedClosedShare_crossedShares (cut' : Bool) :
    (copied.cutIf cut').IsGatedClosedShare crossedShares := by
  have hnn : ∀ R p, 0 ≤ crossedShares R p := by
    rintro (v | j) p
    · exact zero_le_one
    · change (0 : ℝ) ≤ if (show Bool from p) = j then 2 else 0
      split_ifs <;> norm_num
  have hsh : (copied.cutIf cut').IsShareNormalized crossedShares := by
    cases cut' <;> exact isShareNormalized_crossedShares
  refine ⟨hnn, hsh, ?_⟩
  have h1 : ((copied.cutIf cut').maskSub ((copied.cutIf cut').supportOf crossedShares
      hsh.isKeptSet_supportMask)).IsProductive (Sum.inr true) := by
    refine .step ⟨(true : Bool), ?_⟩ fun S hS => absurd ?_ hS
    · refine (mem_supportMask _ _ _).2 ?_
      change (0 : ℝ) < if (true : Bool) = true then 2 else 0
      norm_num
    · refine Nat.eq_zero_of_le_zero ((cutIf_mult_le copied cut' _ S).trans ?_)
      by_cases hSe : S = Sum.inr true
      · subst hSe
        exact (copied_mult_inr_true true true).le
      · exact (copied_mult_inr_eq_zero true true hSe).le
  have h0 : ((copied.cutIf cut').maskSub ((copied.cutIf cut').supportOf crossedShares
      hsh.isKeptSet_supportMask)).IsProductive (Sum.inr false) := by
    refine .step ⟨(false : Bool), ?_⟩ fun S hS => ?_
    · refine (mem_supportMask _ _ _).2 ?_
      change (0 : ℝ) < if (false : Bool) = false then 2 else 0
      norm_num
    · by_cases hSe : S = Sum.inr true
      · rw [hSe]; exact h1
      · refine absurd (Nat.eq_zero_of_le_zero ((cutIf_mult_le copied cut' _ S).trans ?_)) hS
        exact (copied_mult_inr_eq_zero false false hSe).le
  rintro (⟨v, hv⟩ | j)
  · cases v
    · refine .step ⟨(() : Unit), ?_⟩ fun S hS => ?_
      · exact (mem_supportMask _ _ _).2 one_pos
      · rcases S with ⟨v, hv'⟩ | j
        · refine absurd (Nat.eq_zero_of_le_zero ((cutIf_mult_le copied cut' _ _).trans ?_)) hS
          cases v
          · dsimp only [copied, duplicate]
            refine (Fintype.card_eq_zero_iff.2 ⟨fun x => ?_⟩).le
            obtain ⟨⟨S, k⟩, hx⟩ := x
            cases S
            · exact k.elim0
            · exact Sum.inr_ne_inl hx
          · exact absurd rfl hv'
        · cases j
          · exact h0
          · exact h1
    · exact absurd rfl hv
  · cases j
    · exact h0
    · exact h1

/-- **A share mixture of the copies' rows can have a support that is not productive.** The closed
share vector `crossedShares` of the copied grammar is gated on either arm. At the nonnegative
weights that sum to one over the copies of every rule and take the row of `A₀` alone, the share
mixture of the copies' rows (the mixture of `Refinement.copyMixture_theory`) gives `A` the shares
`(2, 0)`, whose support `{⟨A⟩}` is not productive: the mixture is gated on neither arm of the
witness skeleton. -/
theorem not_isGatedClosedShare_copyMixture :
    (∀ cut' : Bool, (copied.cutIf cut').IsGatedClosedShare crossedShares) ∧
      (∀ R', 0 ≤ firstCopyWeight R') ∧
      (∀ R, ∑ R' ∈ refinement.ruleFiber R, firstCopyWeight R' = 1) ∧
      ∀ cut : Bool, ¬ (skeleton.cutIf cut).IsGatedClosedShare
        (refinement.prodFiberTotal fun R' p' => firstCopyWeight R' *
          ((skeleton.n (refinement.vmap R') : ℝ) / (copied.n R' : ℝ)) * crossedShares R' p') := by
  classical
  refine ⟨isGatedClosedShare_crossedShares, ?_, ?_, fun cut h => ?_⟩
  · rintro (v | j)
    · exact zero_le_one
    · cases j
      · exact zero_le_one
      · exact le_rfl
  · intro R
    rw [Coarsening.ruleFiber, Finset.sum_filter, Fintype.sum_sum_type]
    cases R
    · refine (congrArg₂ (· + ·) (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_)
        (Finset.sum_congr rfl (g := fun _ => (0 : ℝ)) ?_)).trans (by simp)
      · rintro ⟨v, hv⟩ -
        cases v
        · exact if_pos rfl
        · exact absurd rfl hv
      · exact fun j _ => if_neg (show ¬ true = false by simp)
    · refine (congrArg₂ (· + ·) (Finset.sum_congr rfl (g := fun _ => (0 : ℝ)) ?_)
        (Finset.sum_congr rfl (g := fun j : Bool => if j then (0 : ℝ) else 1) ?_)).trans (by simp)
      · exact fun x _ => if_neg x.2
      · exact fun j _ => if_pos rfl
  · have hz : refinement.prodFiberTotal (fun R' p' => firstCopyWeight R' *
        ((skeleton.n (refinement.vmap R') : ℝ) / (copied.n R' : ℝ)) * crossedShares R' p') true
        (show skeleton.Production true from true) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hem := (Coarsening.mem_prodFiber _ _ _).1 he
      obtain ⟨⟨v, hv⟩ | j, q⟩ := e
      · exact absurd (congrArg Sigma.fst hem) hv
      · have hq : q = (show skeleton.Production true from true) :=
          eq_of_heq (Sigma.mk.inj hem).2
        subst hq
        cases j
        · exact mul_eq_zero_of_right _ (show (if true = false then (2 : ℝ) else 0) = 0 by simp)
        · exact mul_eq_zero_of_left (mul_eq_zero_of_left
            (show (if true = true then (0 : ℝ) else 1) = 0 by simp) _) _
    have hself : (skeleton.cutIf cut).mult true (show skeleton.Production true from false)
        true ≠ 0 := by
      cases cut
      · exact one_ne_zero
      · refine ((Condensation.cutGraph_mult_of_mem skeleton _
          (Condensation.mem_component_self skeleton true)).trans_ne one_ne_zero)
    have hno : ∀ R, ((skeleton.cutIf cut).maskSub ((skeleton.cutIf cut).supportOf _
        h.share.isKeptSet_supportMask)).IsProductive R → R ≠ true := by
      intro R hR
      induction hR with
      | @step R p hp ih =>
        rintro rfl
        obtain ⟨p, hpm⟩ := p
        have hpos := (mem_supportMask _ _ _).1 hpm
        rcases Bool.eq_false_or_eq_true (show Bool from p) with hp' | hp'
        · have hp'' : p = (show skeleton.Production true from true) := hp'
          subst hp''
          exact absurd hz hpos.ne'
        · have hp'' : p = (show skeleton.Production true from false) := hp'
          subst hp''
          exact ih true hself rfl
    exact hno true (h.productive true) rfl

end WholeCopyCutWitness

end PricedGrammars
