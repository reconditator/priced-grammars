/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CorpusCodelength
public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.ReplicatingPricing

/-!
# The shares handed down when the fine structure of a coarsening is forgotten

A coarsening `c : Coarsening G' G` sends every fine rule to a coarse rule and every production of
a fine rule onto a production of its image; the value-erasing coarsening of an annotation
(`ReplicatingAnnotation.eraseCoarsening`), whose fine rules are the copies of a rule tagged by a
value and whose fine productions are the replicas of a production, is the instance in view.
Forgetting the fine structure is a change from `G'` to `G`, and `G` must then be priced at a share
vector. This file names what that change offers (`Skeleton.ShareRules`) — the opposite
direction to `GrammarCoarsening.Coarsening.shareRules`, which lifts shares from `G` to `G'`.

* **Fibre totals.** At a fine copy `R'` of `R`, each production `p` of `R` collects the total of a
  fine production function over the productions of `R'` sent to `p` (`fiberTotal`, read at a fine
  production; `fiberCount`, read at a coarse one).
* **The keep vector** (`forgetKeepShares`): each production of `R` takes the fiber total of the
  fine shares at a copy of `R`, when every copy gives the same totals; equal shares where the
  copies disagree or `R` has no copy; each row then rescaled to its production count. The fine
  rows are normalised (each divided by its total) before the totals are compared, so a copy's row
  counts only up to the one factor that scales it to its own production count.
* **The law vector** (in `forgetShareRules`): when the fiber totals of the fine pricing
  `chart γ' m'` agree across the copies of every coarse rule, the forgotten rows `forgetRows` are
  rows on `G`, and the law vector is the chart's read-off of them at a coarse charge `γ`
  (`Skeleton.lawShares`); when they disagree for some rule, none.

## Main definitions

* `GrammarCoarsening.Coarsening.fiberTotal` — the total of a fine production function over the
  fine productions with the same image, at the same fine rule.
* `GrammarCoarsening.Coarsening.AgreesAt` — the copies of a coarse rule agree on a fine
  production function.
* `GrammarCoarsening.Coarsening.forgetRows` — the forgotten rows, the fiber totals read at a copy;
  junk `0` off the image of the production maps.
* `GrammarCoarsening.Coarsening.forgetKeepShares` — the keep vector of forgetting.
* `GrammarCoarsening.Coarsening.forgetShareRules` — the keep vector and the optional law vector.

## Main results

* `Coarsening.sum_ite_imgProd_eq_fiberTotal` — summing a fine function over the productions of a
  copy with a given image production gives its fiber total there.
* `Coarsening.chargeConsistent_iff_forall_agreesAt` — agreement at every coarse rule is the
  consistency of `GrammarCoarsening.Coarsening.ChargeConsistent`;
  `Coarsening.forgetRows_apply_of_agreesAt` — at an agreeing rule the forgotten row is the fiber
  total at any copy.
* `Coarsening.fiberTotal_spreadRows` — the fiber totals of spread rows are the pulled-back rows
  (no hypothesis); `Coarsening.forgetRows_spreadRows` — forgetting undoes spreading, along a
  coarsening reaching every coarse rule with onto production maps.
* `Coarsening.normalizeRows_tiedShareLift` — the normalised tied share lift (each fine production
  takes its image's share, spread evenly over the fibre and rescaled to the fine production count)
  of a share vector `m` is the spread of `m(p) / n_R`, along onto production maps.
* `Coarsening.forgetKeepShares_tiedShareLift` — **the round trip**: under the same two
  hypotheses, forgetting from the tied share lift of a share vector `m` returns `m`;
  `ReplicatingAnnotation.forgetKeepShares_eraseCoarsening_tiedShareLift` — the instance of an
  annotation at its refined shares, with no hypothesis beyond `m` a share vector.
* `Coarsening.forgetShareRules_keep`, `forgetShareRules_law`,
  `forgetShareRules_law_of_consistent` — the offer unfolded;
  `Coarsening.forgetShareRules_law_of_chart_eq_spreadRows` — when the fine pricing is the spread
  rows of `Q` (along a coarsening reaching every coarse rule with onto production maps), the law
  vector is `lawShares γ Q`.

* `ReplicatingAnnotation.forgetShareRules_keep_equalShares` — forgetting the values from the equal
  shares of an annotated skeleton at the keep vector hands `G` the shares proportional to the
  replica count, `n_R · q(p) / Σ_{p'} q(p')`, `q(p)` the number of value tuples of `p`; at any
  charges.

## Modeling decisions

* **Pricing coordinates only.** The keep vector is built from shares. The law vector is a read-off
  of the chart: the forgotten rows of the fine pricing name a target law, and the object a grammar
  installs is the share vector `lawShares γ (forgetRows (chart γ' m'))`, never the rows.
* **Agreement is tested on normalised rows for the keep vector.** Fine rows of shares are
  normalised to their production counts, which may differ between copies of one rule; comparing
  the fiber totals of the rows divided by their totals makes the test see the shares and not the
  count. This is what makes the round trip hold along every coarsening reaching every coarse rule
  with onto production maps; where the copies of a rule have equal production counts the test is
  the one on the raw fiber totals of a share vector. The law vector compares the raw fiber totals
  of the pricing.
* **Agreement is compared across rules.** `AgreesAt` and `ChargeConsistent` compare fine
  productions as elements of the type of all coarse productions, so two copies of a rule are
  compared with each other; a copy compared with itself agrees automatically, since a fiber total
  depends on a production only through its image.
* **Fallbacks.** At a coarse rule without a fine copy, or whose copies disagree, the keep vector
  takes equal shares, as `Merge.keepShares` does at a disagreeing component.
* **Parameters supplied by the caller.** The coarse charge `γ` (the family's), the fine charge
  `γ'` and the fine shares `m'` are arguments.

## Scope

Definitions and the lemmas certifying them only. Not proved here: that the law vector, where
offered, is a share vector or prices `G` to the law of `G'` with its fine structure forgotten
(that needs the forgotten rows proper, positive and subcritical, and the carrying of the law
along the derivation map of the coarsening); that the forgotten law of a pricing whose fiber
totals disagree is the pricing of no share vector; that the keep and law vectors agree under a
data charge; that the keep vector is a share vector; any identity with a merge's keep vector
`Merge.keepShares`; any statement about the pricing after forgetting. The round trip needs
every coarse rule to have a fine copy and every production map to be onto.

## Tags

coarsening, forgetting, fiber, share vector, keep vector, law vector, chart, read-off, annotation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening.Coarsening

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- **The fiber total** of a production function `f` of the fine grammar, read at a fine
production `p'` of `R'`: the sum of `f` over the productions of `R'` with the same image as `p'`
(`fiberCount` at that image). It depends on `p'` only through its image. No junk value. -/
noncomputable def fiberTotal (c : Coarsening G' G) (f : G'.ProdFun) : G'.ProdFun :=
  fun R' p' => c.fiberCount f R' (c.emap R' p')

/-- Unfolding the fiber total. -/
theorem fiberTotal_apply (c : Coarsening G' G) (f : G'.ProdFun) (R' : V') (p' : G'.Production R') :
    c.fiberTotal f R' p' = c.fiberCount f R' (c.emap R' p') := rfl

/-- Summing a fine function over the productions of a copy whose image is a given coarse
production gives its fibre total at any production with that image. -/
theorem sum_ite_imgProd_eq_fiberTotal (c : Coarsening G' G) (f : G'.ProdFun) {S' : V'}
    {q₀ : G'.Production S'} {e : Prods G} [DecidableEq (Prods G)] (h : c.imgProd ⟨S', q₀⟩ = e) :
    ∑ q, (if c.imgProd ⟨S', q⟩ = e then f S' q else 0) = c.fiberTotal f S' q₀ := by
  classical
  subst h
  rw [fiberTotal_apply, fiberCount_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => if_congr ?_ rfl rfl
  simp only [imgProd, Sigma.mk.inj_iff, true_and, heq_eq_eq]

/-- The copies of a coarse rule `R` **agree** on a production function `f` of the fine grammar
when any two fine productions, one of them at a copy of `R`, with the same image production
carry the same value. -/
def AgreesAt (c : Coarsening G' G) (f : G'.ProdFun) (R : V) : Prop :=
  ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'), c.vmap R' = R →
    c.imgProd ⟨R', p'⟩ = c.imgProd ⟨S', q'⟩ → f R' p' = f S' q'

/-- **Consistency along a coarsening is agreement at every coarse rule.** -/
theorem chargeConsistent_iff_forall_agreesAt (c : Coarsening G' G) (f : G'.ProdFun) :
    c.ChargeConsistent f ↔ ∀ R, c.AgreesAt f R :=
  ⟨fun h _ R' S' p' q' _ he => h R' S' p' q' he, fun h R' S' p' q' he => h _ R' S' p' q' rfl he⟩

/-- **The forgotten rows** of a production function `f` of the fine grammar: at a coarse
production `p` of `R`, the fiber total of `f` over `p` read at a chosen fine copy of `R` whose
production map reaches `p`. It is meaningful where the copies of `R` agree on the fiber totals
(`forgetRows_apply_of_agreesAt`). JUNK VALUE: `0` at a coarse production that is the image of no
fine production. Applied to the pricing of the fine grammar it names a target law only. -/
noncomputable def forgetRows (c : Coarsening G' G) (f : G'.ProdFun) : G.ProdFun :=
  c.descendCharge (c.fiberTotal f)

/-- **At an agreeing rule the forgotten row is the fiber total at any copy**: at a coarse rule whose
copies agree on the fiber totals of a fine production function, its forgotten row at the image of a
fine production is the fiber total there. -/
theorem forgetRows_apply_of_agreesAt (c : Coarsening G' G) {f : G'.ProdFun} {R' : V'}
    (h : c.AgreesAt (c.fiberTotal f) (c.vmap R')) (p' : G'.Production R') :
    c.forgetRows f (c.vmap R') (c.emap R' p') = c.fiberTotal f R' p' := by
  have hex : ∃ e' : Prods G', c.imgProd e' = ⟨c.vmap R', c.emap R' p'⟩ := ⟨⟨R', p'⟩, rfl⟩
  rw [forgetRows, descendCharge, dif_pos hex]
  have hspec := hex.choose_spec
  exact h _ _ _ _ (congrArg Sigma.fst hspec) hspec

/-- **The fiber totals of spread rows are the pulled-back rows**: summing `Q(p | R) / k` over the
`k` fine productions of a copy with image `p` gives back `Q(p | R)`. -/
theorem fiberTotal_spreadRows (c : Coarsening G' G) (Q : G.ProdFun) :
    c.fiberTotal (c.spreadRows Q) = c.pullProdFun Q := by
  classical
  funext R' p'
  rw [fiberTotal_apply, fiberCount_eq, pullProdFun_apply]
  have hterm : ∀ q ∈ Finset.univ.filter (fun q => c.emap R' q = c.emap R' p'),
      c.spreadRows Q R' q = Q (c.vmap R') (c.emap R' p') /
        (Nat.card {x : G'.Production R' // c.emap R' x = c.emap R' p'} : ℝ) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [spreadRows_apply, hq.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun q => c.emap R' q = c.emap R' p')).card : ℝ) =
      (Nat.card {x : G'.Production R' // c.emap R' x = c.emap R' p'} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : (0 : ℝ) < Nat.card {x : G'.Production R' // c.emap R' x = c.emap R' p'} := by
    have : 0 < Nat.card {x : G'.Production R' // c.emap R' x = c.emap R' p'} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨p', rfl⟩⟩, inferInstance⟩
    exact_mod_cast this
  rw [hcard]
  field_simp

/-- **Forgetting undoes spreading**: along a coarsening reaching every coarse rule and with onto
production maps, the forgotten rows of the spread rows of `Q` are `Q`. -/
theorem forgetRows_spreadRows (c : Coarsening G' G) (hv : Function.Surjective c.vmap)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (Q : G.ProdFun) :
    c.forgetRows (c.spreadRows Q) = Q := by
  funext R p
  obtain ⟨R', rfl⟩ := hv R
  obtain ⟨p', rfl⟩ := hsurj R' p
  rw [forgetRows, fiberTotal_spreadRows]
  exact c.descendCharge_apply (c.chargeConsistent_pullback Q) R' p'

/-- **The normalised rows of a tied share lift are spread rows**: along onto production maps, for
a share vector `m`, the tied share lift divided by its row totals is the spread of
`m(p) / n(R)`. -/
theorem normalizeRows_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    G'.normalizeRows (c.tiedShareLift m) = c.spreadRows fun R p => m R p / G.n R := by
  funext R' p'
  have h := c.sum_tiedShareLift_mul (hsurj R') m (fun _ => 1)
  simp only [mul_one] at h
  rw [hm.2 _] at h
  have hn : (G.n (c.vmap R') : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero (c.vmap R')
  have hn' : (G'.n R' : ℝ) ≠ 0 := by
    have : G'.n R' ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p'⟩).ne'
    exact_mod_cast this
  have hk : (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ) ≠ 0 := by
    have : 0 < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨p', rfl⟩⟩, inferInstance⟩
    exact_mod_cast this.ne'
  rw [normalizeRows_apply, h, div_mul_cancel₀ _ hn, spreadRows_apply, tiedShareLift_apply]
  field_simp

open Classical in
/-- **The shares handed down by forgetting**, from fine shares `m'`: at a coarse rule `R` that has
a fine copy and whose copies agree on the fiber totals of the normalised fine rows
(`normalizeRows m'`, each row divided by its total), each production `p` of `R` takes the
fiber total of its fine productions at a copy; at a rule without a copy, or whose copies
disagree, equal shares; each row then rescaled to its production count `n_R`. Comparing the
normalised rows makes the agreement blind to the one factor by which a copy's row of shares is
scaled to its own production count. JUNK VALUE: the rescaling's (`0` on a row summing to `0`,
as when the fine shares are not positive or a coarse production has no fine preimage). -/
noncomputable def forgetKeepShares (c : Coarsening G' G) (m' : G'.ProdFun) : G.ProdFun :=
  G.rescaleRows fun R p =>
    if (∃ R' : V', c.vmap R' = R) ∧ c.AgreesAt (c.fiberTotal (G'.normalizeRows m')) R then
      c.forgetRows (G'.normalizeRows m') R p else 1

open Classical in
/-- Unfolding the shares handed down by forgetting. -/
theorem forgetKeepShares_apply (c : Coarsening G' G) (m' : G'.ProdFun) (R : V) (p : G.Production R)
    :
    c.forgetKeepShares m' R p = G.rescaleRows (fun R p =>
      if (∃ R' : V', c.vmap R' = R) ∧ c.AgreesAt (c.fiberTotal (G'.normalizeRows m')) R then
        c.forgetRows (G'.normalizeRows m') R p else 1) R p := rfl

/-- **Forgetting the copies of a tied share lift returns the shares**: along a coarsening reaching
every coarse rule whose production maps are onto, for a share vector `m` of the coarse grammar,
the shares handed down by forgetting from the tied share lift of `m` are `m`. -/
theorem forgetKeepShares_tiedShareLift (c : Coarsening G' G) (hv : Function.Surjective c.vmap)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hm : G.IsShareVector m) : c.forgetKeepShares (c.tiedShareLift m) = m := by
  classical
  have hN := c.normalizeRows_tiedShareLift hsurj hm
  have hA : ∀ R, c.AgreesAt (c.fiberTotal (G'.normalizeRows (c.tiedShareLift m))) R := by
    rw [← chargeConsistent_iff_forall_agreesAt, hN, fiberTotal_spreadRows]
    exact c.chargeConsistent_pullback fun R p => m R p / G.n R
  have hraw : (fun R p =>
      if (∃ R' : V', c.vmap R' = R) ∧
          c.AgreesAt (c.fiberTotal (G'.normalizeRows (c.tiedShareLift m))) R then
        c.forgetRows (G'.normalizeRows (c.tiedShareLift m)) R p else 1) =
      fun R p => m R p / G.n R := by
    funext R p
    rw [if_pos ⟨hv R, hA R⟩, hN, c.forgetRows_spreadRows hv hsurj]
  funext R p
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  rw [forgetKeepShares, hraw, rescaleRows_apply, ← Finset.sum_div, hm.2 R, div_self hn,
    div_one]
  field_simp

variable [DecidableEq V]

open Classical in
/-- **What forgetting the fine structure offers** on the coarse grammar `G`, from fine shares `m'`
priced at a fine charge `γ'`: the keep vector `forgetKeepShares m'`; the law vector, when the fiber
totals of the fine pricing `chart γ' m'` agree across the copies of every coarse rule, the chart's
read-off `lawShares`, at a charge `γ` of `G`, of the forgotten rows of that pricing, and none
otherwise. The forgotten rows only name the target; the installed object is the share vector the
chart reads off them. -/
noncomputable def forgetShareRules (c : Coarsening G' G) (γ : G.ProdFun) (γ' m' : G'.ProdFun) :
    ShareRules G where
  keep := some (c.forgetKeepShares m')
  law := if c.ChargeConsistent (c.fiberTotal (G'.chart γ' m')) then
    some (G.lawShares γ (c.forgetRows (G'.chart γ' m'))) else none

/-- The keep vector of forgetting. -/
@[simp]
theorem forgetShareRules_keep (c : Coarsening G' G) (γ : G.ProdFun) (γ' m' : G'.ProdFun) :
    (c.forgetShareRules γ γ' m').keep = some (c.forgetKeepShares m') := rfl

open Classical in
/-- The law vector of forgetting. -/
theorem forgetShareRules_law (c : Coarsening G' G) (γ : G.ProdFun) (γ' m' : G'.ProdFun) :
    (c.forgetShareRules γ γ' m').law = if c.ChargeConsistent (c.fiberTotal (G'.chart γ' m')) then
      some (G.lawShares γ (c.forgetRows (G'.chart γ' m'))) else none := rfl

/-- Forgetting offers, as its law vector, the chart's read-off of the forgotten rows of the fine
pricing, when the copies of every coarse rule agree on the fiber totals of that pricing. -/
theorem forgetShareRules_law_of_consistent (c : Coarsening G' G) (γ : G.ProdFun)
    {γ' m' : G'.ProdFun} (h : c.ChargeConsistent (c.fiberTotal (G'.chart γ' m'))) :
    (c.forgetShareRules γ γ' m').law = some (G.lawShares γ (c.forgetRows (G'.chart γ' m'))) := by
  classical
  rw [forgetShareRules_law, if_pos h]

/-- **A fine pricing that spreads `Q` hands down the chart's read-off of `Q`**: along a coarsening
reaching every coarse rule whose production maps are onto, when the fine pricing `chart γ' m'` is
the spread rows of `Q`, the law vector of forgetting is `lawShares γ Q`. -/
theorem forgetShareRules_law_of_chart_eq_spreadRows (c : Coarsening G' G)
    (hv : Function.Surjective c.vmap) (hsurj : ∀ R' : V', Function.Surjective (c.emap R'))
    (γ : G.ProdFun) {γ' m' : G'.ProdFun} {Q : G.ProdFun} (hQ : G'.chart γ' m' = c.spreadRows Q) :
    (c.forgetShareRules γ γ' m').law = some (G.lawShares γ Q) := by
  have h : c.ChargeConsistent (c.fiberTotal (G'.chart γ' m')) := by
    rw [hQ, fiberTotal_spreadRows]
    exact c.chargeConsistent_pullback Q
  rw [c.forgetShareRules_law_of_consistent γ h, hQ, c.forgetRows_spreadRows hv hsurj]

end GrammarCoarsening.Coarsening

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **Forgetting the values of an annotation at the refined shares returns the shares**: for a
share vector `m` of `G`, the shares handed down by forgetting the values from the refined shares
of the annotation (the tied share lift along the value-erasing coarsening) are `m`. -/
theorem forgetKeepShares_eraseCoarsening_tiedShareLift {m : G.ProdFun} (hm : G.IsShareVector m) :
    (eraseCoarsening G Φ).forgetKeepShares ((eraseCoarsening G Φ).tiedShareLift m) = m :=
  (eraseCoarsening G Φ).forgetKeepShares_tiedShareLift
    (fun R => ⟨⟨R, Classical.arbitrary _⟩, rfl⟩)
    (ReplicatingPricing.eraseCoarsening_emap_surjective G Φ) hm

/-- **Equal shares on the annotation, forgotten at the keep vector, are the shares proportional
to the replica count**: forgetting the values from the equal shares of the annotated skeleton hands
`G` the shares `n_R · q(p) / Σ_{p'} q(p')`, with `q(p) = ∏_S |Φ S| ^ mult(p, S)` the number of value
tuples of `p`, at any charges. -/
theorem forgetShareRules_keep_equalShares {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (Φ : V → Type) [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ (R : V), Nonempty (Φ R)] (γ : G.ProdFun)
    (γ' : (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).ProdFun) :
    PricedGrammars.Skeleton.handOn
    ((PricedGrammars.ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules γ γ'
    (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).equalShares)
    PricedGrammars.Skeleton.SharePolicy.keep = Option.some fun R p ↦ (↑(G.n R) : ℝ) *
    (↑(∏ S, Fintype.card (Φ S) ^ G.mult R p S) : ℝ) / ∑ p', (↑(∏ S, Fintype.card (Φ S) ^ G.mult R p'
    S) : ℝ) := by
  have hq : G.IsShareVector fun R p =>
      (G.n R : ℝ) * ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) /
        ∑ p' : G.Production R, ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p' S : ℕ) : ℝ) :=
    isShareVector_rescaleRows
      (f := fun R p => ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ))
      fun _ p => ReplicatingPricing.replicaCount_pos G Φ p
  rw [← ReplicatingPricing.tiedShareLift_replicaShares G Φ]
  exact handOn_keep_some _
    (((ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules_keep γ γ' _).trans
      (congrArg some (ReplicatingAnnotation.forgetKeepShares_eraseCoarsening_tiedShareLift hq)))

end ReplicatingAnnotation

end PricedGrammars
