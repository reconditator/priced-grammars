/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ChargedPruning
public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Pricing.ChargedLocality

/-!
# The Diversity export vector: existence, uniqueness, bounds and where the charge is one

The export map at shares `m` sends an export vector `pool` to the diversity, from every rule, of the
derivation law of the rows the cut skeleton prices at the charge `γ_pool` and the shares `m`. This
file proves what the Diversity charge needs to enter the cost-family contract, at every share
vector:

* **Triangularity.** The export map at `R` reads the export vector only at rules strictly below `R`:
  the rows at a rule read the charge on its component, the charge reads the export vector strictly
  below, and the diversity from `R` reads the rows only on the down-closure of `R`.
* **One pass.** Hence the lagged iteration is exact at every rule of closure size at most `k` from
  pass `k` on, whatever the start; pass `|V|` is a Diversity export vector, and there is no other.
  This holds on every skeleton.
* **Bounds.** On a skeleton, at a rule whose down-closure is productive, the export
  vector is at least one, its entropy family is summable, and the charge on the productions of the
  rule lies in `(0,1]`. On a productive skeleton this holds everywhere, and the charge has a
  positive lower bound.
* **Where the charge is one.** On a productive skeleton, a production is charged exactly one iff
  every rule it references outside its component, and every rule below such a rule, has a single
  production.
* **The logarithmic record** `−ln γ_D` is nonnegative on a productive skeleton and vanishes on a
  component referencing nothing outside, so on no preconditioned skeleton is it positive on every
  active production.
* **The ticket.** The Diversity export vector and charge are positive on every skeleton, so the
  Diversity family (`diversityFamily`, and `UniformCostFamily.diversity` on every type of rules)
  holds the skeleton ticket of the cost-family contract with no hypothesis beyond the ticket's own.

## Main definitions

* `diversityFamily` — the Diversity charge as a cost family.
* `UniformCostFamily.diversity` — the Diversity family on every type of rules.

## Main results

* `Skeleton.diversityExportVector_pos`, `Skeleton.diversityCharge_pos` — the Diversity export vector
  and the Diversity charge are positive on every skeleton.
* `diversityFamily_hasSkeletonTicket` — the Diversity family holds the skeleton ticket, with no
  hypothesis beyond the ticket's own.
* `Skeleton.derivationDiversity_congr_of_eqOn_downClosure`,
  `Skeleton.diversityRows_congr_of_eq_strictlyBelow`,
  `Skeleton.exportMap_congr_of_eq_strictlyBelow` — triangularity of the export map.
* `Skeleton.exportIter_eq_exportIter_of_closureSize_le`,
  `Skeleton.isDiversityExportVector_diversityExportVectorAt`,
  `Skeleton.eq_of_isDiversityExportVector`,
  `Skeleton.existsUnique_isDiversityExportVector` — one pass, existence and uniqueness.
* `Skeleton.derivSilence`, `Skeleton.derivUnsilence` — the transport of derivations into
  the skeleton that keeps only the references of a reference-closed set
  (`Skeleton.silenceOutside` of `ChargedPruning`).
* `Skeleton.one_le_exportMap_of_downClosure`,
  `Skeleton.summable_negMulLog_prob_of_downClosure`,
  `Skeleton.one_le_diversityExportVectorAt_of_downClosure`,
  `Skeleton.diversityExportVectorAt_local_ticket` — the local bounds.
* `Skeleton.diversityExportVectorAt_ticket` — existence, uniqueness and bounds at a share vector on
  a productive skeleton, with a positive lower bound of the charge.
* `Skeleton.derivationDiversity_eq_one_iff`, `Skeleton.diversityExportVectorAt_eq_one_iff`,
  `Skeleton.diversityChargeAt_eq_one_iff`, `Skeleton.diversityCharge_eq_one_iff` —
  where the diversity and the charge are one.
* `Skeleton.diversityLogVariety_nonneg`,
  `Skeleton.diversityLogVariety_eq_zero_of_isolated`,
  `Skeleton.not_isActiveCharge_diversityLogVariety` — the logarithmic record.
* `Skeleton.derivationEntropy_pos_iff` — at proper, strictly positive, subcritical rows on a
  productive skeleton, the entropy from `s` is positive exactly when some rule reachable from `s`
  (the start included) has at least two productions.
* `Skeleton.diversityChargedLfp_diversityExportVectorAt_pos`,
  `Skeleton.isPositiveLaw_diversityRows_diversityExportVectorAt`,
  `Skeleton.isSubcriticalLaw_diversityRows_diversityExportVectorAt` — at a share vector on a
  productive skeleton, the from-zero solve at the Diversity export vector is positive
  and its rows are a strictly positive subcritical law.
* `Skeleton.diversityCharge_mem_Ioc_maskPrecondition`,
  `Skeleton.isProperLaw_diversityBase_maskPrecondition`,
  `Skeleton.isPositiveLaw_diversityBase_maskPrecondition`,
  `Skeleton.isSubcriticalLaw_diversityBase_maskPrecondition` — for the masked skeleton of a kept
  set, preconditioned at a start from which every rule reached in it is productive there, the
  Diversity charge lies in `(0, 1]` and the rows of the Diversity base are a proper, strictly
  positive, subcritical law.

## Modeling decisions

* **Pricing coordinates only.** Every Diversity row is the pricing output of the cut skeleton at
  solved charges. The silenced skeleton is a device of proof: it deletes references of rules that
  the statement at hand never reads, and its rows agree with those of the skeleton on the
  down-closure.
* **No order on components.** Existence and uniqueness are read off the well-founded order strictly
  below; the lagged iteration updates every rule at every pass.
* **The lower bound of the charge** is the least charge `Condensation.cmin` at the export vector, so
  no `Nonempty` instance on the productions is needed.
* **The Diversity ticket needs no hypothesis.** The export map is a diversity, i.e. the exponential
  of an entropy, so it is positive on any skeleton at any shares and any pool. The ticket therefore
  never reads its hypotheses on the skeleton and the production (preconditioned, productive,
  active); they stay in the statement because the contract of a cost family is stated with them.

## Scope

Existence, uniqueness and the one-pass freezing of the Diversity export vector, and its positivity,
hold on every skeleton (they use only the triangular reading of the export map); the bounds are
stated at a share vector and for a productive down-closure. Nothing here computes the Diversity
export vector in closed form, compares Diversity export vectors at two share vectors, or says how
the charge moves with the export vector.

## Tags

diversity, export vector, export map, triangular, one pass, charge bound, entry ticket
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Triangularity and one pass -/

section Triangular

/-- **The diversity from `R` reads the rows only on the down-closure of `R`.** -/
theorem derivationDiversity_congr_of_eqOn_downClosure {Q Q' : G.ProdFun} {R : V}
    (h : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, Q T p = Q' T p) :
    G.derivationDiversity Q R = G.derivationDiversity Q' R := by
  rw [derivationDiversity_eq, derivationDiversity_eq, derivationEntropy_eq, derivationEntropy_eq]
  refine congrArg Real.exp (tsum_congr fun τ => ?_)
  rw [prob_congr_of_reachClosed (fun _ hT _ _ hp => PoweredDivergence.mem_downClosure_of_mult hT hp)
    h τ ((Condensation.mem_downClosure G R R).2 (Or.inl rfl))]

/-- **The Diversity rows at a rule read the export vector only strictly below it**, at any
shares. -/
theorem diversityRows_congr_of_eq_strictlyBelow {pool pool' : V → ℝ} (m : G.ProdFun) {T : V}
    (h : ∀ S, Condensation.StrictlyBelow G S T → pool S = pool' S) (p : G.Production T) :
    G.diversityRows pool m T p = G.diversityRows pool' m T p :=
  (G.diversityPricing_congr_on_component
    (fun _ hS q => Condensation.charge_congr_of_eq_off_component G pool pool'
      (fun U hU hTU => h U ⟨hTU, hU⟩) hS q)
    (fun _ _ _ => rfl)).2.1 T (Condensation.mem_component_self G T) p

/-- **Triangularity of the export map**: at all shares, the export map at `R` reads the export
vector only at the rules strictly below `R`. -/
theorem exportMap_congr_of_eq_strictlyBelow {pool pool' : V → ℝ} (m : G.ProdFun) {R : V}
    (h : ∀ S, Condensation.StrictlyBelow G S R → pool S = pool' S) :
    G.exportMap m pool R = G.exportMap m pool' R := by
  rw [exportMap_apply, exportMap_apply]
  exact G.derivationDiversity_congr_of_eqOn_downClosure fun T hT p =>
    G.diversityRows_congr_of_eq_strictlyBelow m
      (fun S hS => h S (Condensation.strictlyBelow_of_mem_downClosure G hT hS)) p

/-- **One pass**: from any two starts, at any shares, the lagged iterations agree at a rule `R` once
both have made at least as many passes as the closure size of `R` (the number of rules in its
down-closure). -/
theorem exportIter_eq_exportIter_of_closureSize_le (m : G.ProdFun) (pool₀ pool₁ : V → ℝ) (R : V) :
    ∀ k j : ℕ, Condensation.closureSize G R ≤ k → Condensation.closureSize G R ≤ j →
      G.exportIter m pool₀ k R = G.exportIter m pool₁ j R := by
  induction R using Condensation.strictlyBelow_induction G with
  | h R ih =>
    intro k j hk hj
    have h1 := Condensation.one_le_closureSize G R
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.mpr (by omega)
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.mpr (by omega)
    rw [exportIter_succ, exportIter_succ]
    refine (G.exportMap_congr_of_eq_strictlyBelow m fun S hS => ?_)
    have := Condensation.closureSize_lt_of_strictlyBelow G hS
    exact ih S hS k j (by omega) (by omega)

/-- **The vector `Skeleton.diversityExportVectorAt m` at any shares is a Diversity export vector**,
on every skeleton. -/
theorem isDiversityExportVector_diversityExportVectorAt (m : G.ProdFun) :
    G.IsDiversityExportVector m (G.diversityExportVectorAt m) := by
  refine ⟨fun S => G.exportIter_pos m 1 (fun _ => one_pos) _ S, funext fun R => ?_⟩
  rw [diversityExportVectorAt_eq, ← exportIter_succ]
  exact G.exportIter_eq_exportIter_of_closureSize_le m 1 1 R _ _
    ((Finset.card_le_univ _).trans (Nat.le_succ _)) (Finset.card_le_univ _)

/-- **Uniqueness of the Diversity export vector**, on every skeleton: two export vectors at the
same shares agree. -/
theorem eq_of_isDiversityExportVector {m : G.ProdFun} {pool pool' : V → ℝ}
    (h : G.IsDiversityExportVector m pool) (h' : G.IsDiversityExportVector m pool') :
    pool = pool' := by
  funext R
  induction R using Condensation.strictlyBelow_induction G with
  | h R ih =>
    rw [← congrFun h.2 R, ← congrFun h'.2 R]
    exact G.exportMap_congr_of_eq_strictlyBelow m ih

/-- **Existence and uniqueness of the Diversity export vector** at all shares. -/
theorem existsUnique_isDiversityExportVector (m : G.ProdFun) :
    ∃! pool : V → ℝ, G.IsDiversityExportVector m pool :=
  ⟨G.diversityExportVectorAt m, G.isDiversityExportVector_diversityExportVectorAt m,
    fun _ h => G.eq_of_isDiversityExportVector h (G.isDiversityExportVector_diversityExportVectorAt
        m)⟩

end Triangular

/-! ### The skeleton silenced outside a reference-closed set -/

section Silence

variable {G} {D : Finset V}

variable (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
include hD

/-- Inside a reference-closed set one step of the cut solve is the same on the skeleton and on the
skeleton silenced outside the set, at any export vector and shares, from states agreeing on the set.
-/
theorem cutGraph_chargedPhiAtShares_silenceOutside (pool : V → ℝ) (m : G.ProdFun) {x x' : V → ℝ}
    (hx : ∀ S ∈ D, x' S = x S) {T : V} (hT : T ∈ D) :
    (Condensation.cutGraph (G.silenceOutside D)).chargedPhiAtShares
        (Condensation.charge (G.silenceOutside D) pool) m x' T =
      (Condensation.cutGraph G).chargedPhiAtShares (Condensation.charge G pool) m x T := by
  have hc : ∀ p : G.Production T,
      (Condensation.cutGraph (G.silenceOutside D)).prodCharge
          (Condensation.charge (G.silenceOutside D) pool) x' p =
        (Condensation.cutGraph G).prodCharge (Condensation.charge G pool) x p := by
    intro p
    change Condensation.charge (G.silenceOutside D) pool T p +
        ∑ S, ((Condensation.cutGraph (G.silenceOutside D)).mult T p S : ℝ) * x' S =
      Condensation.charge G pool T p + ∑ S, ((Condensation.cutGraph G).mult T p S : ℝ) * x S
    refine congrArg₂ (· + ·) (charge_silenceOutside hD pool hT p)
      (Finset.sum_congr rfl fun S _ => ?_)
    have hm := cutGraph_mult_silenceOutside hD hT p S
    by_cases hS : (Condensation.cutGraph G).mult T p S = 0
    · rw [hm, hS, Nat.cast_zero, zero_mul, zero_mul]
    · have hS' : G.mult T p S ≠ 0 := by
        by_cases hmem : S ∈ Condensation.component G T
        · rwa [Condensation.cutGraph_mult_of_mem G p hmem] at hS
        · exact absurd (Condensation.cutGraph_mult_of_not_mem G p hmem) hS
      rw [hm, hx S (hD T hT p S hS')]
  have hs : ∑ p : G.Production T, m T p *
        ((Condensation.cutGraph (G.silenceOutside D)).prodCharge
          (Condensation.charge (G.silenceOutside D) pool) x' p)⁻¹ =
      ∑ p : G.Production T, m T p *
        ((Condensation.cutGraph G).prodCharge (Condensation.charge G pool) x p)⁻¹ :=
    Finset.sum_congr rfl fun p _ => by rw [hc p]
  unfold chargedPhiAtShares
  exact congrArg (fun s : ℝ => (G.n T : ℝ) / s) hs

/-- Inside a reference-closed set the iterates from zero of the cut solve are the same on the
skeleton and on the skeleton silenced outside the set, at any export vector and shares. -/
theorem cutGraph_iterate_silenceOutside (pool : V → ℝ) (m : G.ProdFun) (k : ℕ) :
    ∀ T ∈ D, ((Condensation.cutGraph (G.silenceOutside D)).chargedPhiAtShares
        (Condensation.charge (G.silenceOutside D) pool) m)^[k] 0 T =
      ((Condensation.cutGraph G).chargedPhiAtShares (Condensation.charge G pool) m)^[k] 0 T := by
  induction k with
  | zero =>
    intro T _
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
  | succ k ih =>
    intro T hT
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cutGraph_chargedPhiAtShares_silenceOutside hD pool m ih hT

/-- Inside a reference-closed set the Diversity from-zero solve is the same on the skeleton and on
the skeleton silenced outside the set, at any export vector and shares. -/
theorem diversityChargedLfp_silenceOutside (pool : V → ℝ) (m : G.ProdFun) {T : V} (hT : T ∈ D) :
    (G.silenceOutside D).diversityChargedLfp pool m T = G.diversityChargedLfp pool m T :=
  iSup_congr fun k => cutGraph_iterate_silenceOutside hD pool m k T hT

/-- Inside a reference-closed set the Diversity rows are the same on the skeleton and on the
skeleton silenced outside the set, at any export vector and shares. -/
theorem diversityRows_silenceOutside (pool : V → ℝ) (m : G.ProdFun) {T : V} (hT : T ∈ D)
    (p : G.Production T) :
    (G.silenceOutside D).diversityRows pool m T p = G.diversityRows pool m T p := by
  have hin : (G.silenceOutside D).diversityInSum pool m T p = G.diversityInSum pool m T p := by
    change ∑ S ∈ Condensation.component (G.silenceOutside D) T,
        ((G.silenceOutside D).mult T p S : ℝ)
            * (G.silenceOutside D).diversityChargedLfp pool m S =
      ∑ S ∈ Condensation.component G T, (G.mult T p S : ℝ) * G.diversityChargedLfp pool m S
    rw [component_silenceOutside hD hT]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSD : S ∈ D := by
      rcases (Condensation.mem_component_iff G T S).1 hS with rfl | ⟨hTS, -⟩
      · exact hT
      · exact Condensation.mem_of_reach_of_reachClosed G hD hT hTS
    rw [silenceOutside_mult_of_mem hT, diversityChargedLfp_silenceOutside hD pool m hSD]
  have hw : (G.silenceOutside D).diversityProdCharge pool m T p =
      G.diversityProdCharge pool m T p := by
    rw [diversityProdCharge_eq_charge_add_inSum,
        diversityProdCharge_eq_charge_add_inSum, hin,
      charge_silenceOutside hD pool hT p]
  change m T p * (G.silenceOutside D).diversityChargedLfp pool m T /
      ((G.n T : ℝ) * (G.silenceOutside D).diversityProdCharge pool m T p) =
    m T p * G.diversityChargedLfp pool m T / ((G.n T : ℝ)
        * G.diversityProdCharge pool m T p)
  rw [hw, diversityChargedLfp_silenceOutside hD pool m hT]

/-- **The silenced skeleton is productive** when `D` is closed under references and every rule of
`D` is productive. -/
theorem productive_silenceOutside (hprod : ∀ T ∈ D, G.IsProductive T) :
    (G.silenceOutside D).Productive := by
  have key : ∀ T, G.IsProductive T → T ∈ D → (G.silenceOutside D).IsProductive T := by
    intro T hT
    induction hT with
    | @step T p _ ih =>
      intro hTD
      exact .step p fun S hS => by
        rw [silenceOutside_mult_of_mem hTD] at hS
        exact ih S hS (hD T hTD p S hS)
  intro T
  by_cases hT : T ∈ D
  · exact key T (hprod T hT) hT
  · obtain ⟨p⟩ : Nonempty (G.Production T) := G.nonempty T
    exact .step p fun S hS => absurd (silenceOutside_mult_of_not_mem hT p S) hS

omit hD in
/-- **A derivation of `G` from a rule of a reference-closed set is a derivation of the skeleton
silenced outside that set**: the same productions at every node. -/
def derivSilence : ∀ {T : V}, G.Derivation T → T ∈ D → (G.silenceOutside D).Derivation T
  | T, .node p ch, hT => .node p fun S i =>
      derivSilence (ch S (Fin.cast (silenceOutside_mult_of_mem (G := G) hT p S) i))
        (hD T hT p S (Fin.cast (silenceOutside_mult_of_mem (G := G) hT p S) i).pos.ne')

/-- **A derivation of the skeleton silenced outside a reference-closed set, from a rule of that set,
is a derivation of `G`**: the same productions at every node. -/
def derivUnsilence : ∀ {T : V}, (G.silenceOutside D).Derivation T → T ∈ D → G.Derivation T
  | T, .node p ch, hT => .node p fun S i =>
      derivUnsilence (ch S (Fin.cast (silenceOutside_mult_of_mem (G := G) hT p S).symm i))
        (hD T hT p S i.pos.ne')

/-- Unsilencing undoes silencing, on the derivations from a rule of a reference-closed set. -/
theorem derivUnsilence_derivSilence {T : V} (τ : G.Derivation T) (hT : T ∈ D) :
    derivUnsilence hD (derivSilence hD τ hT) hT = τ := by
  induction τ with
  | @node R p ch ih =>
    simp only [derivSilence, derivUnsilence, ih, Fin.cast_cast, Fin.cast_eq_self]

/-- Silencing is injective on the derivations from a rule of a reference-closed set. -/
theorem derivSilence_injective {T : V} (hT : T ∈ D) :
    Function.Injective fun τ : G.Derivation T => derivSilence hD τ hT :=
  Function.LeftInverse.injective (g := fun σ => derivUnsilence hD σ hT)
    fun τ => derivUnsilence_derivSilence hD τ hT

/-- Silencing keeps the likelihood of a derivation from a rule of a reference-closed set, under any
rows. -/
theorem prob_derivSilence (Q : G.ProdFun) {T : V} (τ : G.Derivation T) (hT : T ∈ D) :
    Derivation.prob (G := G.silenceOutside D) Q (derivSilence hD τ hT) = τ.prob Q := by
  induction τ with
  | @node R p ch ih =>
    rw [derivSilence.eq_def]
    dsimp only
    rw [Derivation.prob_node, Derivation.prob_node]
    refine congrArg _ (Fintype.prod_equiv (Equiv.sigmaCongrRight fun S =>
      finCongr (silenceOutside_mult_of_mem (G := G) hT p S)) _ _ fun c => ?_)
    exact ih _ _ _

end Silence

/-! ### The local bounds -/

section Local

variable {G}

/-- **The export map is at least one at a rule whose down-closure is productive**, at a positive
export vector and a share vector, on a skeleton. -/
theorem one_le_exportMap_of_downClosure {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : ∀ S ∈ Condensation.downClosure G R, G.IsProductive S) :
    1 ≤ G.exportMap m pool R := by
  have hD : ∀ T ∈ Condensation.downClosure G R, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 →
      S ∈ Condensation.downClosure G R := fun T hT _ _ hp =>
    PoweredDivergence.mem_downClosure_of_mult hT hp
  have hRD : R ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  have hprop := (diversityRows_isProperLaw_and_summable
    (G.silenceOutside (Condensation.downClosure G R)) (productive_silenceOutside hD hR)
    hpool hm).1
  rw [exportMap_apply, derivationDiversity_eq, derivationEntropy_eq]
  refine Real.one_le_exp (tsum_nonneg fun τ => ?_)
  rw [← prob_derivSilence hD _ τ hRD, prob_congr_of_reachClosed (silenceOutside_reachClosed hD)
    (fun T hT p => (diversityRows_silenceOutside hD pool m hT p).symm) _ hRD]
  exact EntropyLedger.negMulLog_prob_nonneg hprop _

/-- **The entropy family of the Diversity rows is summable from a rule whose down-closure is
productive**, at a positive export vector and a share vector, on a skeleton. -/
theorem summable_negMulLog_prob_of_downClosure {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : ∀ S ∈ Condensation.downClosure G R, G.IsProductive S) :
    Summable fun τ : G.Derivation R => Real.negMulLog (τ.prob (G.diversityRows pool m)) := by
  have hD : ∀ T ∈ Condensation.downClosure G R, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 →
      S ∈ Condensation.downClosure G R := fun T hT _ _ hp =>
    PoweredDivergence.mem_downClosure_of_mult hT hp
  have hRD : R ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  have hsum := (diversityRows_isProperLaw_and_summable
    (G.silenceOutside (Condensation.downClosure G R)) (productive_silenceOutside hD hR)
    hpool hm).2.2.2 R
  refine ((hsum.comp_injective (derivSilence_injective hD hRD))).congr fun τ => ?_
  simp only [Function.comp_apply]
  rw [prob_congr_of_reachClosed (silenceOutside_reachClosed hD)
    (fun T hT p => diversityRows_silenceOutside hD pool m hT p) _ hRD, prob_derivSilence hD _ τ hRD]

/-- **The Diversity export vector at any shares is at least one at a rule whose down-closure is
productive**, on a skeleton. Here `m` is a share vector. -/
theorem one_le_diversityExportVectorAt_of_downClosure {m : G.ProdFun}
    (hm : G.IsShareVector m) {R : V}
    (hR : ∀ S ∈ Condensation.downClosure G R, G.IsProductive S) :
    1 ≤ G.diversityExportVectorAt m R := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 :=
    Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨R⟩)
  rw [diversityExportVectorAt_eq, hk, exportIter_succ]
  exact one_le_exportMap_of_downClosure (G.exportIter_pos m 1 (fun _ => one_pos) k) hm hR

/-- **The local entry ticket of the Diversity charge**: on a skeleton, at every
share vector and every rule whose down-closure is productive, the Diversity export vector at the
rule is at least one, its entropy family is summable, and the charge at the export vector lies in
`(0,1]` on every production of the rule. -/
theorem diversityExportVectorAt_local_ticket (m : G.ProdFun) (hm :
    G.IsShareVector m)
    (R : V) (hR : ∀ S ∈ Condensation.downClosure G R, G.IsProductive S) :
    1 ≤ G.diversityExportVectorAt m R ∧
    Summable (fun τ : G.Derivation R =>
      Real.negMulLog (τ.prob (G.diversityRows (G.diversityExportVectorAt m) m))) ∧
    ∀ p : G.Production R, 0 < G.diversityChargeAt m R p ∧ G.diversityChargeAt m R p ≤ 1 := by
  refine ⟨one_le_diversityExportVectorAt_of_downClosure hm hR,
    summable_negMulLog_prob_of_downClosure
      (fun S => G.exportIter_pos m 1 (fun _ => one_pos) _ S) hm hR, fun p => ?_⟩
  refine Condensation.charge_pos_and_le_one G fun S hS hp => ?_
  have hSR : Condensation.StrictlyBelow G S R :=
    Condensation.strictlyBelow_of_mult_ne_zero G (Condensation.mem_component_self G R) hp hS
  have hSD : S ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R S).2 (Or.inr
      hSR.1)
  exact one_le_diversityExportVectorAt_of_downClosure hm fun T hT =>
    hR T (Condensation.downClosure_subset_of_mem G hSD hT)

/-- **The entry ticket of the Diversity charge** at every share vector, on a productive skeleton:
there is exactly one Diversity export vector, the vector
`Skeleton.diversityExportVectorAt m` at the shares; it is at least one everywhere, its entropy
family is summable from every rule, the charge at it lies in `(0,1]` on every production and has a
positive lower bound. -/
theorem diversityExportVectorAt_ticket (hG : G.Productive) (m : G.ProdFun)
    (hm : G.IsShareVector m) :
    (∃! pool : V → ℝ, G.IsDiversityExportVector m pool) ∧
    G.IsDiversityExportVector m (G.diversityExportVectorAt m) ∧
    (∀ S, 1 ≤ G.diversityExportVectorAt m S) ∧
    (∀ S, Summable fun τ : G.Derivation S =>
      Real.negMulLog (τ.prob (G.diversityRows (G.diversityExportVectorAt m) m))) ∧
    (∀ R (p : G.Production R), 0 < G.diversityChargeAt m R p ∧ G.diversityChargeAt m R p ≤ 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), c ≤ G.diversityChargeAt m R p :=
  ⟨G.existsUnique_isDiversityExportVector m, G.isDiversityExportVector_diversityExportVectorAt m,
    G.one_le_diversityExportVectorAt hG hm,
    (G.diversityRows_isProperLaw_and_summable hG
      (G.isDiversityExportVector_diversityExportVectorAt m).1 hm).2.2.2,
    G.diversityChargeAt_pos_and_le_one hG hm,
    Condensation.cmin G (G.diversityExportVectorAt m),
    Condensation.cmin_pos G _ (G.isDiversityExportVector_diversityExportVectorAt m).1,
    fun R p => Condensation.cmin_le_charge G _ R p⟩

end Local

/-! ### Where the diversity is one -/

section One

variable {G}

omit [DecidableEq V] in
/-- **A detour through a reference**: under proper rows on a productive skeleton, for every
derivation from a rule that a production of `S` references, some derivation from `S` is at most
as likely. -/
theorem exists_derivation_prob_le_of_mult_ne_zero (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {S U : V} {p : G.Production S} (hp : G.mult S p U ≠ 0)
    (σ : G.Derivation U) : ∃ τ : G.Derivation S, τ.prob Q ≤ σ.prob Q := by
  classical
  let ch : ∀ T, Fin (G.mult S p T) → G.Derivation T := fun T _ =>
    if h : T = U then h ▸ σ else Classical.choice (G.nonempty_derivation_of_isProductive (hG T))
  let c₀ : (Σ T, Fin (G.mult S p T)) := ⟨U, ⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have hc₀ : ch c₀.1 c₀.2 = σ := dif_pos rfl
  refine ⟨.node p ch, ?_⟩
  rw [Derivation.prob_node, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀), hc₀]
  have hQ1 : Q S p ≤ 1 := by
    have h := Finset.single_le_sum (fun q _ => hQ.1 S q) (Finset.mem_univ p)
    rwa [hQ.2 S] at h
  have hrest : ∏ c ∈ Finset.univ.erase c₀, (ch c.1 c.2).prob Q ≤ 1 :=
    Finset.prod_le_one (fun _ _ => EntropyLedger.prob_nonneg hQ _)
      (fun _ _ => EntropyLedger.prob_le_one hQ _)
  have hσ := EntropyLedger.prob_nonneg hQ σ
  have hrest0 : 0 ≤ ∏ c ∈ Finset.univ.erase c₀, (ch c.1 c.2).prob Q :=
    Finset.prod_nonneg fun _ _ => EntropyLedger.prob_nonneg hQ _
  calc Q S p * (σ.prob Q * ∏ c ∈ Finset.univ.erase c₀, (ch c.1 c.2).prob Q)
      ≤ 1 * (σ.prob Q * 1) :=
        mul_le_mul hQ1 (mul_le_mul_of_nonneg_left hrest hσ) (mul_nonneg hσ hrest0) zero_le_one
    _ = σ.prob Q := by ring

/-- **Every production below `S` bounds a derivation from `S`**: under proper rows on a
productive skeleton, for every production `q` of a rule of the down-closure of `S`, some
derivation from `S` has likelihood at most `Q(q)`. -/
theorem exists_derivation_prob_le (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {S T : V} (hT : T ∈ Condensation.downClosure G S) (q : G.Production T) :
    ∃ τ : G.Derivation S, τ.prob Q ≤ Q T q := by
  have base : ∃ τ : G.Derivation T, τ.prob Q ≤ Q T q := by
    refine ⟨.node q fun U _ => Classical.choice (G.nonempty_derivation_of_isProductive (hG U)),
      ?_⟩
    rw [Derivation.prob_node]
    exact mul_le_of_le_one_right (hQ.1 T q) (Finset.prod_le_one
      (fun _ _ => EntropyLedger.prob_nonneg hQ _) (fun _ _ => EntropyLedger.prob_le_one hQ _))
  obtain ⟨σ, hσ⟩ := base
  rcases (Condensation.mem_downClosure G S T).1 hT with rfl | hST
  · exact ⟨σ, hσ⟩
  · clear hT
    induction hST using Relation.TransGen.head_induction_on with
    | single h =>
      obtain ⟨p, hp⟩ := h
      obtain ⟨τ, hτ⟩ := exists_derivation_prob_le_of_mult_ne_zero hG hQ hp σ
      exact ⟨τ, hτ.trans hσ⟩
    | head h _ ih =>
      obtain ⟨p, hp⟩ := h
      obtain ⟨τ', hτ'⟩ := ih
      obtain ⟨τ, hτ⟩ := exists_derivation_prob_le_of_mult_ne_zero hG hQ hp τ'
      exact ⟨τ, hτ.trans hτ'⟩

/-- **The diversity is one exactly when nothing below branches**: under proper, strictly positive
rows with a summable entropy family from `S`, on a productive skeleton, the
diversity from `S` is one iff every rule of the down-closure of `S` has a single production. -/
theorem derivationDiversity_eq_one_iff (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {S : V}
    (hsum : Summable fun τ : G.Derivation S => Real.negMulLog (τ.prob Q)) :
    G.derivationDiversity Q S = 1 ↔ ∀ T ∈ Condensation.downClosure G S, G.n T = 1 := by
  rw [derivationDiversity_eq, derivationEntropy_eq, Real.exp_eq_one_iff]
  constructor
  · intro h0 T hT
    have hzero := (hasSum_zero_iff_of_nonneg fun τ => EntropyLedger.negMulLog_prob_nonneg hQ τ).1
      (h0 ▸ hsum.hasSum)
    have hone : ∀ τ : G.Derivation S, τ.prob Q = 1 := by
      intro τ
      have hpos := RootConditioning.prob_pos hQpos τ
      have h := congrFun hzero τ
      rw [Pi.zero_apply, Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h hpos.ne'
      · rcases Real.log_eq_zero.1 h with h | h | h
        · exact absurd h hpos.ne'
        · exact h
        · linarith
    have hge : ∀ q : G.Production T, 1 ≤ Q T q := fun q => by
      obtain ⟨τ, hτ⟩ := exists_derivation_prob_le hG hQ hT q
      rwa [hone τ] at hτ
    have hcard : (Finset.univ : Finset (G.Production T)).card • (1 : ℝ) ≤ ∑ q, Q T q :=
      Finset.card_nsmul_le_sum _ _ _ fun q _ => hge q
    rw [hQ.2 T, Finset.card_univ, nsmul_eq_mul, mul_one] at hcard
    have h1 : G.n T ≤ 1 := by exact_mod_cast hcard
    have h2 : G.n T ≠ 0 := G.n_ne_zero T
    omega
  · intro h
    have hQ1 : ∀ T ∈ Condensation.downClosure G S, ∀ q : G.Production T,
        Q T q = (fun _ _ => (1 : ℝ) : G.ProdFun) T q := by
      intro T hT q
      have : Subsingleton (G.Production T) := Fintype.card_le_one_iff_subsingleton.mp (h T hT).le
      have h1 := hQ.2 T
      rwa [Fintype.sum_subsingleton _ q] at h1
    have hprob : ∀ τ : G.Derivation S, τ.prob Q = 1 := fun τ => by
      rw [prob_congr_of_reachClosed (fun T hT _ _ hp =>
        PoweredDivergence.mem_downClosure_of_mult hT hp) hQ1 τ
        ((Condensation.mem_downClosure G S S).2 (Or.inl rfl)), Derivation.prob_eq]
      simp
    simp [hprob]

/-- **The Diversity export vector at any shares is one exactly when nothing below branches**, on a
productive skeleton. Here `m` is a share vector. -/
theorem diversityExportVectorAt_eq_one_iff (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) (S : V) :
    G.diversityExportVectorAt m S = 1 ↔ ∀ T ∈ Condensation.downClosure G S, G.n T = 1 := by
  have hF := G.isDiversityExportVector_diversityExportVectorAt m
  obtain ⟨hprop, hpos, -, hsum⟩ := G.diversityRows_isProperLaw_and_summable hG hF.1 hm
  rw [← congrFun hF.2 S, exportMap_apply]
  exact derivationDiversity_eq_one_iff hG hprop hpos (hsum S)

end One

end Skeleton

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Positivity of the Diversity export vector and charge -/

/-- The Diversity export vector is positive at every rule: it is an iterate of the export map
from the constant pool `1`. -/
theorem diversityExportVector_pos (R : V) : 0 < G.diversityExportVector R := by
  rw [G.diversityExportVector_eq, G.diversityExportVectorAt_eq]
  exact G.exportIter_pos _ 1 (fun _ => zero_lt_one) _ R

/-- The Diversity charge is positive on every production of every rule of every skeleton. -/
theorem diversityCharge_pos (R : V) (p : G.Production R) : 0 < G.diversityCharge R p := by
  rw [G.diversityCharge_eq]
  exact Condensation.charge_pos G G.diversityExportVector G.diversityExportVector_pos R p

/-! ### Where the charge is one, and the logarithmic record -/

/-- **The charge at the Diversity export vector at any shares is one exactly when nothing below
branches**: on a productive skeleton, a production is charged one iff every rule of the down-closure
of every rule it references outside its component has a single production. Here `m` is a share
vector. -/
theorem diversityChargeAt_eq_one_iff (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    G.diversityChargeAt m R p = 1 ↔
      ∀ S, S ∉ Condensation.component G R → G.mult R p S ≠ 0 →
        ∀ T ∈ Condensation.downClosure G S, G.n T = 1 := by
  rw [diversityChargeAt_eq,
    Condensation.charge_eq_one_iff G fun S _ _ => G.one_le_diversityExportVectorAt hG hm S]
  exact forall_congr' fun S => imp_congr_right fun _ => imp_congr_right fun _ =>
    diversityExportVectorAt_eq_one_iff hG hm S

/-- **The Diversity charge of a production is one exactly when nothing below it offers a choice**:
every rule at or below a reference of the production that leaves the component has a single
production. Here the skeleton is productive. -/
theorem diversityCharge_eq_one_iff (hG : G.Productive) (R : V)
    (p : G.Production R) :
    G.diversityCharge R p = 1 ↔
      ∀ S, S ∉ Condensation.component G R → G.mult R p S ≠ 0 →
        ∀ T ∈ Condensation.downClosure G S, G.n T = 1 :=
  G.diversityChargeAt_eq_one_iff hG isShareVector_equalShares R p

/-- **The logarithmic record is nonnegative**, on a productive skeleton. -/
theorem diversityLogVariety_nonneg (hG : G.Productive) (R : V) (p : G.Production
    R) :
    0 ≤ G.diversityLogVariety R p := by
  rw [diversityLogVariety_apply, neg_nonneg]
  exact Real.log_nonpos (G.diversityCharge_pos R p).le (G.diversityCharge_le_one hG R p)

/-- **The logarithmic record vanishes on a component referencing nothing outside.** -/
theorem diversityLogVariety_eq_zero_of_isolated {R : V}
    (h : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, ∀ T ∉ Condensation.component G R,
      G.mult S q T = 0) :
    ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, G.diversityLogVariety S q = 0 := by
  intro S hS q
  have hc := Condensation.component_eq_of_mem G hS
  have hb : Condensation.below G G.diversityExportVector S q = 1 := by
    rw [Condensation.below]
    refine Finset.prod_eq_one fun T hT => ?_
    rw [h S hS q T (hc ▸ (Finset.mem_filter.mp hT).2), pow_zero]
  rw [diversityLogVariety_apply, diversityCharge_eq, Condensation.charge, hb, inv_one, Real.log_one,
    neg_zero]

/-- **The logarithmic record is not an active charge** at any start at which a skeleton
is preconditioned: a component at the bottom of the condensation references nothing outside,
so the record vanishes on its productions, which are active. -/
theorem not_isActiveCharge_diversityLogVariety {s : V}
    (hs : G.IsPreconditioned s) : ¬ G.IsActiveCharge s G.diversityLogVariety := by
  intro hact
  obtain ⟨R, -, hmin⟩ :=
    (Condensation.wellFounded_strictlyBelow G).has_min Set.univ ⟨s, Set.mem_univ _⟩
  obtain ⟨p⟩ : Nonempty (G.Production R) := G.nonempty R
  have hiso : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, ∀ T ∉ Condensation.component G
      R,
      G.mult S q T = 0 := fun S hS q T hT => by
    by_contra hne
    exact hmin T (Set.mem_univ _) (Condensation.strictlyBelow_of_mult_ne_zero G hS hne hT)
  exact (hact R (hs R) p).ne'
    (G.diversityLogVariety_eq_zero_of_isolated hiso R (Condensation.mem_component_self G R) p)


/-- **The Diversity export vector is the diversity of the base law it prices**: at every rule `S`,
`derivationDiversity (base rows) S = eff_D(S)`. -/
theorem derivationDiversity_diversityBase_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) : G.derivationDiversity G.diversityBase.rows =
    G.diversityExportVector := by
  have h := (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2
  funext S
  have hS := congrFun h S
  rw [exportMap_apply] at hS
  rw [diversityBase_rows, diversityExportVector_eq]
  exact hS

open MeasureTheory Matrix in
/-- **The entropy is positive exactly when there is a choice.** On a productive skeleton,
at proper, strictly positive, subcritical rows, the entropy of the derivation law from `s`
is positive iff some rule of the down-closure of `s` (the start included) has at least two
productions. -/
theorem derivationEntropy_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) : (0 : ℝ) < G.derivationEntropy Q s ↔ ∃ R ∈
    PricedGrammars.Condensation.downClosure G s, (2 : ℕ) ≤ G.n R := by
  have hnonneg : 0 ≤ G.derivationEntropy Q s := by
    have h := G.one_le_derivationDiversity hQp s
    rwa [derivationDiversity_eq, Real.one_le_exp_iff] at h
  have hiff := derivationDiversity_eq_one_iff hprod hQp hQpos
    (EntropyLedger.summable_negMulLog_prob G hQp hsub s)
  rw [derivationDiversity_eq, Real.exp_eq_one_iff] at hiff
  rw [hnonneg.lt_iff_ne', Ne, hiff]
  push Not
  constructor
  · rintro ⟨R, hR, h1⟩
    have h0 : G.n R ≠ 0 := G.n_ne_zero R
    exact ⟨R, hR, by omega⟩
  · rintro ⟨R, hR, h2⟩
    exact ⟨R, hR, by omega⟩

end Skeleton

/-! ### The Diversity cost family -/

section DiversityFamily

/-- The **Diversity cost family**: on every skeleton it charges the Diversity charge. -/
noncomputable def diversityFamily (V : Type*) [Fintype V] [DecidableEq V] : CostFamily V where
  charge G := G.diversityCharge

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The charge of the Diversity family is the Diversity charge. -/
@[simp]
theorem diversityFamily_charge (G : Skeleton V) :
    (diversityFamily V).charge G = G.diversityCharge := rfl

/-- The Diversity family has a **skeleton ticket**: its charge is positive on every active
production of every preconditioned, productive skeleton. -/
theorem diversityFamily_hasSkeletonTicket : (diversityFamily V).HasSkeletonTicket :=
  fun G _ _ _ R _ p => G.diversityCharge_pos R p

end DiversityFamily

universe u

namespace UniformCostFamily

/-- **The Diversity family** on every type of rules. -/
noncomputable def diversity : UniformCostFamily.{u} where
  family V _ _ := diversityFamily V

end UniformCostFamily

/-- At a share vector on a productive skeleton, the from-zero solve at the
Diversity export vector is positive. -/
theorem Skeleton.diversityChargedLfp_diversityExportVectorAt_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) : (0 : ℝ) <
    G.diversityChargedLfp (G.diversityExportVectorAt m) m R :=
  (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
    (G.isDiversityExportVector_diversityExportVectorAt m).1 hm.1).2 R

/-- **The Diversity rows at a share vector are strictly positive**: on a productive skeleton, at a
share vector and the Diversity export vector at those shares, the Diversity rows give every
production a strictly positive probability. -/
theorem Skeleton.isPositiveLaw_diversityRows_diversityExportVectorAt {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) : G.IsPositiveLaw (G.diversityRows
    (G.diversityExportVectorAt m) m) :=
  (G.diversityRows_isProperLaw_and_summable hG
    (G.isDiversityExportVector_diversityExportVectorAt m).1 hm).2.1

/-- **The Diversity rows at a share vector are subcritical**: on a productive skeleton, at a share
vector and the Diversity export vector at those shares, the mean matrix of the Diversity rows has
spectral radius below one. -/
theorem Skeleton.isSubcriticalLaw_diversityRows_diversityExportVectorAt {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) : G.IsSubcriticalLaw
    (G.diversityRows (G.diversityExportVectorAt m) m) :=
  (G.diversityRows_isProperLaw_and_summable hG
    (G.isDiversityExportVector_diversityExportVectorAt m).1 hm).2.2.1

/-- On the masked skeleton of a kept set, preconditioned at a start from which every rule reached in
the masked skeleton is productive there, the Diversity charge lies in `(0, 1]` on every production.
-/
theorem Skeleton.diversityCharge_mem_Ioc_maskPrecondition {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ (R : V), (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (R : ↥((G.maskSub A).reachSet s))
    (p : ((G.maskSub A).precondition s).Production R) : (0 : ℝ) < ((G.maskSub A).precondition
    s).diversityCharge R p ∧ ((G.maskSub A).precondition s).diversityCharge R p ≤ (1 : ℝ) :=
  (diversityExportVectorAt_ticket ((G.maskSub A).productive_precondition s hgate) _
    isShareVector_equalShares).2.2.2.2.1 R p

/-- **The Diversity base of a preconditioned masked skeleton is a proper law.** On the masked
skeleton of a kept set, preconditioned at a start from which every rule reached in the masked
skeleton is productive there, the rows of the Diversity base are nonnegative and sum to one at every
rule. -/
theorem Skeleton.isProperLaw_diversityBase_maskPrecondition {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ (R : V), (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    : ((G.maskSub A).precondition s).IsProperLaw ((G.maskSub
    A).precondition s).diversityBase.rows :=
  (((G.maskSub A).precondition s).diversityRows_isProperLaw_and_summable
    ((G.maskSub A).productive_precondition s hgate)
    ((G.maskSub A).precondition s).diversityExportVector_pos isShareVector_equalShares).1

/-- **The Diversity base of a preconditioned masked skeleton is strictly positive.** On the masked
skeleton of a kept set, preconditioned at a start from which every rule reached in the masked
skeleton is productive there, the rows of the Diversity base give every production a strictly
positive probability. -/
theorem Skeleton.isPositiveLaw_diversityBase_maskPrecondition {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ (R : V), (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    : ((G.maskSub A).precondition s).IsPositiveLaw ((G.maskSub
    A).precondition s).diversityBase.rows :=
  (((G.maskSub A).precondition s).diversityRows_isProperLaw_and_summable
    ((G.maskSub A).productive_precondition s hgate)
    ((G.maskSub A).precondition s).diversityExportVector_pos isShareVector_equalShares).2.1

/-- **The Diversity base of a preconditioned masked skeleton is subcritical.** On the masked
skeleton of a kept set, preconditioned at a start from which every rule reached in the masked
skeleton is productive there, the mean matrix of the rows of the Diversity base has spectral radius
below one. -/
theorem Skeleton.isSubcriticalLaw_diversityBase_maskPrecondition {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ (R : V), (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    : ((G.maskSub A).precondition s).IsSubcriticalLaw ((G.maskSub
    A).precondition s).diversityBase.rows :=
  (((G.maskSub A).precondition s).diversityRows_isProperLaw_and_summable
    ((G.maskSub A).productive_precondition s hgate)
    ((G.maskSub A).precondition s).diversityExportVector_pos isShareVector_equalShares).2.2.1

end PricedGrammars
