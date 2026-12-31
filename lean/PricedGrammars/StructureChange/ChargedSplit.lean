/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargedCertificate
public import PricedGrammars.Skeleton.ChargedDerivation
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.StructureChange.ProductionProfileCount

/-!
# Splitting a rule into copies: the charged base at the tied field

Replacing a rule by context-distinguished copies is, here, a *coarsening*
`c : Coarsening G' G` from the split grammar to the original: its rule map
(`GrammarCoarsening.Coarsening.vmap`) collapses the copies, its production map
(`GrammarCoarsening.Coarsening.emap`) sends each copy's productions to the original rule's
productions, and its reference map matches references. This file treats the two structural
conditions under which such a replacement leaves the charged base's solved charges and
assignment where they were.

* `GrammarCoarsening.Coarsening.IsRowBijective` — every copy carries its original's whole row: the
  production map of each fine rule is a bijection onto the productions of its image.
* `PreservesCondensation` — the components of the split grammar are exactly the preimages
  of the components of the original: a copy lies in the component of `R'` exactly when its
  image lies in the component of `R'`'s image.

## Main results

* `mult_eq_sum_fiber` — **the aggregation everything rides on**: a production of the
  image rule sends a coarse rule exactly as many children as the fine production sends
  to the fine rules lying over it. The reference correspondence is the whole content, and no
  property of complete derivations enters.
* `component_preimage`, `isStay_iff`, `n_tied`, `productive_of_isRowBijective` — the structural
  consequences: components and stays transport under `PreservesCondensation`, out-degrees and
  productivity under `IsRowBijective`. Productivity needs row-bijectivity and nothing about
  derivations: a copy's production sends children only to rules lying over the references of the
  original's production.
* `below_tied`, `charge_tied`, `baseProdCharge_tied`, `basePhi_tied` — under `PreservesCondensation`
  the count below, the charge and the base production charge of a production, and for a
  row-bijective coarsening also the base operator, are unchanged at the **tied field**
  `pool ∘ vmap`, and at a tied state.
* `baseChargedLfp_tied`, `baseAssign_tied` — under both conditions, at a strictly positive field of
  a productive original, the base solved charge of a copy is that of the rule it copies, and the
  base assignment of a copy's production is the assignment of its image.
* `derivProbAt_forget_of_tied`, `exists_forget_eq` — complete derivations: at an assignment of the
  split read off the original's through the rule and production maps, the image of a derivation of a
  copy carries the same probability; and, for a row-bijective coarsening, **every derivation of the
  original from a copied rule is the image of a derivation of the copy**.
* `GrammarCoarsening.Coarsening.stayMult_vmap_eq_sum` — the stay multiplicity of an image
  production counts the reference occurrences of the fine production whose rule maps into the
  component of the image; `GrammarCoarsening.Coarsening.stayMult_vmap_eq_of_preservesCondensation` —
  under `PreservesCondensation` the stay multiplicities of a fine production and of its image are
  equal.

## Modeling decisions

* **A split is a coarsening.** The split grammar and the original are `Skeleton`s over
  finite rule types, related by `c : Coarsening G' G` from the split to the original. The
  two structural conditions are taken only where used: `mult_eq_sum_fiber`,
  `derivProbAt_forget_of_tied` and `GrammarCoarsening.Coarsening.stayMult_vmap_eq_sum` need
  neither; `component_preimage`, `isStay_iff`, `below_tied`, `charge_tied`,
  `baseProdCharge_tied` and
  `GrammarCoarsening.Coarsening.stayMult_vmap_eq_of_preservesCondensation` need only
  `PreservesCondensation`; `n_tied`, `productive_of_isRowBijective` and
  `exists_forget_eq` need only `IsRowBijective`; `basePhi_tied`, `baseChargedLfp_tied` and
  `baseAssign_tied` need both.
* **Standing hypotheses on the original only.** Where a solve is involved, productivity
  is assumed of `G`; it transfers to the split (`productive_of_isRowBijective`).
* **The tied field.** On the split the export vector is the original's composed with
  `c.vmap`; the per-production statements hold at any field, the solved-charge and
  assignment statements at any strictly positive field of the original.
* **Pricing output.** The base assignment is the pricing output of the charged base, whose
  charge is the reciprocal of the count below; the statements compare two such outputs and edit
  no probability.

## Scope

* **Only the charged base's charge.** The pricing statements are about the charged base, at its
  own charge (the reciprocal of the count below); none is stated for an arbitrary positive
  charge. The structural statements (`mult_eq_sum_fiber`, `exists_forget_eq`,
  `derivProbAt_forget_of_tied`, and the two stay-multiplicity statements on
  `GrammarCoarsening.Coarsening`) concern the coarsening, its components and its complete
  derivations and involve no charge.
* **Base objects only.** The statements transport the base solved charge and the base
  assignment; no statement here identifies the charged base of the split as a whole with a
  lift of the original's, and no statement about the global (self-consistent) objects is made.
* **Nothing priced about a split that merges or divides a component.** A split that changes the
  condensation is outside every pricing-transport statement in this file; the structural statements
  that do not assume `PreservesCondensation` (`mult_eq_sum_fiber`, `n_tied`,
  `productive_of_isRowBijective`, `exists_forget_eq`, `derivProbAt_forget_of_tied`,
  `GrammarCoarsening.Coarsening.stayMult_vmap_eq_sum`) still apply. What the pricing does at such a
  split is not stated here. `PreservesCondensation` is a hypothesis to be checked, not a
  normalisation.
* **Nothing about the harmonic assignment.** The invariance of the solved charges of the global
  pricing under a structural replacement is a separate statement about a different construction
  and is not touched here.
* **No sharpness claim.** That condensation preservation is *sufficient* is what is
  proved; whether it is necessary is not stated here.

## Implementation notes

* Both grammars are explicit leading arguments of every declaration, as elsewhere in
  this layer.
* The tied field is written `fun S' => pool (c.vmap S')` throughout; it is `pool ∘ c.vmap`.
* `exists_forget_eq` is an existence statement, not a lifting function: the derivation
  of the copy is built by choice from the induction hypothesis, so no dependent
  recursion over a transported multiplicity type is needed anywhere.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

open PricedGrammars.GrammarCoarsening

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-! ### The split, as an arrow -/

/-- A coarsening **preserves the condensation** when the components of the fine grammar
are exactly the preimages of the components of the coarse one: a fine rule lies in the
component of `R'` exactly when its image lies in the component of `R'`'s image. -/
def PreservesCondensation (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) : Prop :=
  ∀ R' S' : V', S' ∈ component G' R' ↔ c.vmap S' ∈ component G (c.vmap R')

/-- The production map of a row-bijective coarsening, as an equivalence. -/
noncomputable def emapEquiv (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (href : c.IsRowBijective) (R' : V') :
    G'.Production R' ≃ G.Production (c.vmap R') :=
  Equiv.ofBijective (c.emap R') (href R')

omit [DecidableEq V] [DecidableEq V'] in
lemma emap_emapEquiv_symm (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (href : c.IsRowBijective) (R' : V') (p : G.Production (c.vmap R')) :
    c.emap R' ((emapEquiv G' G c href R').symm p) = p :=
  (emapEquiv G' G c href R').apply_symm_apply p

/-! ### The multiplicity aggregation -/

omit [DecidableEq V] [DecidableEq V'] in
/-- **The coarse multiplicity is the fiber sum of the fine multiplicities.** A
production of the image rule sends a coarse rule exactly as many children as the
fine production sends to the fine rules over it. -/
theorem mult_eq_sum_fiber (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (R' : V') (p' : G'.Production R') (T : V) :
    G.mult (c.vmap R') (c.emap R' p') T = ∑ S' ∈ Coarsening.ruleFiber c T, G'.mult R' p' S' := by
  classical
  have hfib : (Finset.univ.filter fun S' : V' => c.vmap S' = T) = Coarsening.ruleFiber c T := by
    ext S'; simp
  rw [ProductionProfileCount.mult_emap_eq_card_fiber c p' T, Fintype.card_subtype,
      Finset.card_filter,
    Fintype.sum_sigma, ← hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S' _ => ?_
  by_cases h : c.vmap S' = T
  · simp [h]
  · simp [h]

/-! ### Regrouping over the fibers -/

omit [DecidableEq V'] in
/-- **Regrouping a product over the fine rules lying over a set of coarse rules.** -/
lemma prod_fiber (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    {M : Type*} [CommMonoid M] (D : Finset V) (f : V' → M) :
    ∏ S ∈ D, ∏ S' ∈ Coarsening.ruleFiber c S, f S'
      = ∏ S' ∈ Finset.univ.filter (fun S' => c.vmap S' ∈ D), f S' := by
  classical
  refine Eq.trans (Finset.prod_congr rfl fun S hS => ?_)
    (Finset.prod_fiberwise_of_maps_to (t := D) (g := c.vmap)
      (fun S' hS' => (Finset.mem_filter.mp hS').2) f)
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext S'
  simp only [Coarsening.mem_ruleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hS, h⟩, fun h => h.2⟩

omit [DecidableEq V'] in
/-- **Regrouping a sum over the fine rules lying over a set of coarse rules.** -/
lemma sum_fiber (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    {M : Type*} [AddCommMonoid M] (D : Finset V) (f : V' → M) :
    ∑ S ∈ D, ∑ S' ∈ Coarsening.ruleFiber c S, f S'
      = ∑ S' ∈ Finset.univ.filter (fun S' => c.vmap S' ∈ D), f S' := by
  classical
  refine Eq.trans (Finset.sum_congr rfl fun S hS => ?_)
    (Finset.sum_fiberwise_of_maps_to (t := D) (g := c.vmap)
      (fun S' hS' => (Finset.mem_filter.mp hS').2) f)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S'
  simp only [Coarsening.mem_ruleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hS, h⟩, fun h => h.2⟩

/-! ### What a condensation-preserving refinement fixes -/

/-- **The component of a copy is the preimage of the component of its image.** Here the coarsening
preserves the condensation. -/
lemma component_preimage (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (hpres : PreservesCondensation G' G c) (R' : V') :
    component G' R' = Finset.univ.filter (fun S' => c.vmap S' ∈ component G (c.vmap R')) := by
  ext S'
  simpa using hpres R' S'

/-- **A fine production is a stay exactly when its image is.** Here the coarsening preserves the
condensation. -/
lemma isStay_iff (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (hpres : PreservesCondensation G' G c) (R' : V') (p' : G'.Production R') :
    IsStay G' R' p' ↔ IsStay G (c.vmap R') (c.emap R' p') := by
  constructor
  · rintro ⟨S', hS', hm⟩
    refine ⟨c.vmap S', (hpres R' S').mp hS', ?_⟩
    have hle : G'.mult R' p' S' ≤ G.mult (c.vmap R') (c.emap R' p') (c.vmap S') := by
      rw [mult_eq_sum_fiber G' G c R' p' (c.vmap S')]
      exact Finset.single_le_sum (f := fun U' => G'.mult R' p' U') (fun _ _ => Nat.zero_le _)
        ((Coarsening.mem_ruleFiber c (c.vmap S') S').mpr rfl)
    exact fun h0 => hm (Nat.le_zero.mp (h0 ▸ hle))
  · rintro ⟨S, hS, hm⟩
    rw [mult_eq_sum_fiber G' G c R' p' S] at hm
    obtain ⟨S', hS', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    refine ⟨S', (hpres R' S').mpr ?_, hne⟩
    rw [(Coarsening.mem_ruleFiber c S S').mp hS']
    exact hS

omit [DecidableEq V] [DecidableEq V'] in
/-- **A copy has as many productions as the rule it copies.** Here the coarsening is a bijection on
every row. -/
lemma n_tied (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (href : c.IsRowBijective) (R' : V') : G'.n R' = G.n (c.vmap R') :=
  Fintype.card_of_bijective (href R')

omit [DecidableEq V] [DecidableEq V'] in
/-- **Productivity passes to a row-bijective coarsening.** Every copy carries its original's whole
row, and a production of the copy sends children only to rules lying over the references of the
original's production. Here `G` is productive. -/
lemma productive_of_isRowBijective (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (href : c.IsRowBijective) (hG : G.Productive) : G'.Productive := by
  have key : ∀ T : V, G.IsProductive T → ∀ R' : V', c.vmap R' = T → G'.IsProductive R' := by
    intro T hT
    induction hT with
    | @step T p _ ih =>
        intro R' hR
        subst hR
        refine .step ((emapEquiv G' G c href R').symm p) fun S' hS' => ?_
        refine ih (c.vmap S') ?_ S' rfl
        have hm := mult_eq_sum_fiber G' G c R' ((emapEquiv G' G c href R').symm p) (c.vmap S')
        rw [emap_emapEquiv_symm] at hm
        have hle : G'.mult R' ((emapEquiv G' G c href R').symm p) S'
            ≤ G.mult (c.vmap R') p (c.vmap S') := by
          rw [hm]
          exact Finset.single_le_sum
            (f := fun U' => G'.mult R' ((emapEquiv G' G c href R').symm p) U')
            (fun _ _ => Nat.zero_le _) ((Coarsening.mem_ruleFiber c (c.vmap S') S').mpr rfl)
        exact fun h0 => hS' (Nat.le_zero.mp (h0 ▸ hle))
  exact fun R' => key (c.vmap R') (hG (c.vmap R')) R' rfl

/-! ### The tied field: the cut solve transports -/

/-- **The count below a production is unchanged at the tied field.** Here the coarsening preserves
the condensation, and the tied field is a field of the original read through the rule map. -/
lemma below_tied (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (hpres : PreservesCondensation G' G c) (pool : V → ℝ) (R' : V') (p' : G'.Production R') :
    below G' (fun S' => pool (c.vmap S')) R' p' = below G pool (c.vmap R') (c.emap R' p') := by
  classical
  have hD : ∀ S ∈ (Finset.univ.filter fun S : V => S ∉ component G (c.vmap R')),
      pool S ^ G.mult (c.vmap R') (c.emap R' p') S
        = ∏ S' ∈ Coarsening.ruleFiber c S, pool (c.vmap S') ^ G'.mult R' p' S' := by
    intro S _
    rw [mult_eq_sum_fiber G' G c R' p' S, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun S' hS' => by rw [(Coarsening.mem_ruleFiber c S S').mp hS']
  rw [below, below, Finset.prod_congr rfl hD,
    prod_fiber G' G c (Finset.univ.filter fun S : V => S ∉ component G (c.vmap R'))
      fun S' => pool (c.vmap S') ^ G'.mult R' p' S']
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext S'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (hpres R' S')

/-- **The charge of a production, the reciprocal of the count below it, is unchanged at the tied
field.** Here the coarsening preserves the condensation, and the tied field is a field of the
original read through the rule map. -/
lemma charge_tied (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (hpres : PreservesCondensation G' G c) (pool : V → ℝ) (R' : V') (p' : G'.Production R') :
    charge G' (fun S' => pool (c.vmap S')) R' p' = charge G pool (c.vmap R') (c.emap R' p') := by
  rw [charge, charge, below_tied G' G c hpres pool R' p']

/-- **The base production charge is unchanged at the tied field and a tied state.** Here the
coarsening preserves the condensation, and the tied field and the tied state are those of the
original read through the rule map. -/
lemma baseProdCharge_tied (G' : Skeleton V') (G : Skeleton V) (c :
    Coarsening G' G)
    (hpres : PreservesCondensation G' G c) (pool x : V → ℝ) (R' : V') (p' : G'.Production R') :
    baseProdCharge G' (fun S' => pool (c.vmap S')) (fun S' => x (c.vmap S')) R' p'
      = baseProdCharge G pool x (c.vmap R') (c.emap R' p') := by
  classical
  have hsum : ∀ S ∈ component G (c.vmap R'),
      (G.mult (c.vmap R') (c.emap R' p') S : ℝ) * x S
        = ∑ S' ∈ Coarsening.ruleFiber c S, (G'.mult R' p' S' : ℝ) * x (c.vmap S') := by
    intro S _
    rw [mult_eq_sum_fiber G' G c R' p' S, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S' hS' => by rw [(Coarsening.mem_ruleFiber c S S').mp hS']
  rw [baseProdCharge, baseProdCharge, charge_tied G' G c hpres pool R' p',
      Finset.sum_congr rfl hsum,
    sum_fiber G' G c (component G (c.vmap R')) fun S' => (G'.mult R' p' S' : ℝ) * x (c.vmap S'),
    ← component_preimage G' G c hpres R']

/-- **The base operator is unchanged at the tied field and a tied state.** Here the coarsening is a
bijection on every row and preserves the condensation, and the tied field and the tied state are
those of the original read through the rule map. -/
lemma basePhi_tied (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (href : c.IsRowBijective) (hpres : PreservesCondensation G' G c) (pool x : V → ℝ)
    (R' : V') :
    basePhi G' (fun S' => pool (c.vmap S')) (fun S' => x (c.vmap S')) R'
      = basePhi G pool x (c.vmap R') := by
  have hsum : ∑ p' : G'.Production R',
        (baseProdCharge G' (fun S' => pool (c.vmap S')) (fun S' => x (c.vmap S')) R' p')⁻¹
      = ∑ p : G.Production (c.vmap R'), (baseProdCharge G pool x (c.vmap R') p)⁻¹ :=
    Fintype.sum_bijective (c.emap R') (href R') _ _ fun p' => by
      rw [baseProdCharge_tied G' G c hpres pool x R' p']
  rw [basePhi, basePhi, hsum, n_tied G' G c href R']

/-- **The base solved charge of a copy is the base solved charge of the rule it copies.** Here `G`
is productive, the field `pool` is strictly positive, and the coarsening `c` is a bijection on every
row and preserves the condensation. -/
theorem baseChargedLfp_tied (G' : Skeleton V') (G : Skeleton V) (c :
    Coarsening G' G)
    (href : c.IsRowBijective) (hpres : PreservesCondensation G' G c) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (hG : G.Productive) :
    baseChargedLfp G' (fun S' => pool (c.vmap S')) = fun S' =>
        baseChargedLfp G pool (c.vmap S') := by
  rcases isEmpty_or_nonempty V' with hE | hN
  · funext S'
    exact (IsEmpty.false S').elim
  · exact baseChargedLfp_eq_of_fixedPoint G' (fun S' => pool (c.vmap S')) (fun S' => hpool _)
      (productive_of_isRowBijective G' G c href hG)
      (fun S' => (baseChargedLfp_pos G pool hpool hG _).le) fun R' => by
        rw [basePhi_tied G' G c href hpres pool (baseChargedLfp G pool) R']
        exact basePhi_baseChargedLfp G pool hpool hG (c.vmap R')

/-- **The base assignment of a copy's production is the assignment of its image.** Here `G` is
productive, the field `pool` is strictly positive, and the coarsening `c` is a bijection on every
row and preserves the condensation. -/
theorem baseAssign_tied (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (href : c.IsRowBijective) (hpres : PreservesCondensation G' G c) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (hG : G.Productive) (R' : V')
    (p' : G'.Production R') :
    baseAssign G' (fun S' => pool (c.vmap S')) R' p'
      = baseAssign G pool (c.vmap R') (c.emap R' p') := by
  simp only [baseAssign, baseP]
  rw [baseChargedLfp_tied G' G c href hpres pool hpool hG, n_tied G' G c href R',
    baseProdCharge_tied G' G c hpres pool (baseChargedLfp G pool) R' p']

/-! ### Derivations: the image of a fine derivation -/

omit [DecidableEq V] in
/-- The product of an assignment over a derivation is unchanged by transport along an equality of
its root rule. -/
lemma derivProbAt_relabel (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) {U S : V}
    (h : U = S) (t : G.Derivation U) : derivProbAt G P (relabel h t) = derivProbAt G P t := by
  subst h
  rfl

omit [DecidableEq V] in
/-- Reading a child family at two equal references. -/
lemma relabel_ref_congr (G : Skeleton V) {R : V} {p : G.Production R}
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    {a b : Σ S : V, Fin (G.mult R p S)} (hab : a = b) :
    relabel (congrArg Sigma.fst hab) (ch a.1 a.2) = ch b.1 b.2 := by
  subst hab
  rfl

omit [DecidableEq V] [DecidableEq V'] in
/-- **The image of a derivation carries the same probability at a tied assignment.** Here the
assignment of the fine grammar is that of the original read through the rule and production maps. -/
lemma derivProbAt_forget_of_tied (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (P : ∀ R : V, G.Production R → ℝ) (P' : ∀ R' : V', G'.Production R' → ℝ)
    (hP : ∀ (R' : V') (p' : G'.Production R'), P' R' p' = P (c.vmap R') (c.emap R' p')) :
    ∀ {R' : V'} (τ' : G'.Derivation R'),
      derivProbAt G P (Coarsening.forget c R' τ') = derivProbAt G' P' τ' := by
  intro R' τ'
  induction τ' with
  | @node R₀ p' ch' ih =>
      rw [Coarsening.forget_node, derivProbAt_node, derivProbAt_node, hP]
      refine congrArg (fun z => P (c.vmap R₀) (c.emap R₀ p') * z) ?_
      refine Eq.trans (Finset.prod_congr rfl fun x _ => ?_)
        (Equiv.prod_comp (c.ref R₀ p') fun y => derivProbAt G' P' (ch' y.1 y.2))
      rw [derivProbAt_relabel]
      exact ih _ _

/-! ### Every derivation of the original is the image of a derivation of a copy -/

omit [DecidableEq V] [DecidableEq V'] in
/-- The rule of a fine reference lies over the rule of the coarse reference it comes from. -/
lemma ref_symm_fst (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (R' : V') (q' : G'.Production R') (y : Σ S' : V', Fin (G'.mult R' q' S')) :
    c.vmap y.1 = ((c.ref R' q').symm y).1 := by
  have h := c.ref_fst R' q' ((c.ref R' q').symm y)
  rwa [Equiv.apply_symm_apply] at h

omit [DecidableEq V] [DecidableEq V'] in
/-- **Taking images is onto at a row-bijective coarsening.** Every derivation of the
original grammar from a rule copied by `R'` is the image of a derivation of the fine
grammar from `R'`. -/
lemma exists_forget_eq (G' : Skeleton V') (G : Skeleton V) (c : Coarsening G' G)
    (href : c.IsRowBijective) :
    ∀ {T : V} (t : G.Derivation T) (R' : V') (h : c.vmap R' = T),
      ∃ t' : G'.Derivation R', relabel h (Coarsening.forget c R' t') = t := by
  intro T t
  induction t with
  | @node T p ch ih =>
      intro R' hR
      subst hR
      obtain ⟨q', hq⟩ := (href R').2 p
      subst hq
      choose F hF using fun y : Σ S' : V', Fin (G'.mult R' q' S') =>
        ih ((c.ref R' q').symm y).1 ((c.ref R' q').symm y).2 y.1
          (ref_symm_fst G' G c R' q' y)
      refine ⟨.node q' fun S' j => F ⟨S', j⟩, ?_⟩
      rw [relabel_rfl, Coarsening.forget_node]
      refine congrArg (fun k => Skeleton.Derivation.node (c.emap R' q') k)
        (funext fun S => funext fun i => ?_)
      have h2 := relabel_ref_congr G ch
        (Equiv.symm_apply_apply (c.ref R' q') (⟨S, i⟩ : Σ U : V, Fin _))
      rw [← hF (c.ref R' q' ⟨S, i⟩), relabel_relabel] at h2
      exact h2

omit [DecidableEq V] [DecidableEq V'] in
/-- **Taking images is onto**, read at the image rule itself. Here the coarsening is a bijection on
every row. -/
lemma exists_forget_eq_self (G' : Skeleton V') (G : Skeleton V)
    (c : Coarsening G' G) (href : c.IsRowBijective) (R' : V')
    (t : G.Derivation (c.vmap R')) : ∃ t' : G'.Derivation R', Coarsening.forget c R' t' = t :=
  exists_forget_eq G' G c href t R' rfl

end Condensation

open PricedGrammars.Condensation in
/-- **The stay multiplicity of an image production, read on the fine rules**: it counts the
reference occurrences of the fine production whose rule maps into the component of the image. -/
theorem GrammarCoarsening.Coarsening.stayMult_vmap_eq_sum {V : Type*} {V' : Type*} [Fintype V]
    [DecidableEq V] [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) (R' : V') (p' : G'.Production
        R') :
    PricedGrammars.Condensation.stayMult G (c.vmap R') (c.emap R' p') = ∑ S' with c.vmap S'
    ∈ PricedGrammars.Condensation.component G (c.vmap R'), G'.mult R' p' S' := by
  unfold stayMult
  simp_rw [mult_eq_sum_fiber G' G c R' p']
  exact sum_fiber G' G c _ _

open PricedGrammars.Condensation in
/-- **Stay multiplicities agree when the components are preimages of components.** -/
theorem GrammarCoarsening.Coarsening.stayMult_vmap_eq_of_preservesCondensation {V : Type*}
    {V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (h : PricedGrammars.Condensation.PreservesCondensation G' G c) (R' : V')
    (p' : G'.Production R') : PricedGrammars.Condensation.stayMult G (c.vmap R') (c.emap R'
        p') =
    PricedGrammars.Condensation.stayMult G' R' p' := by
  rw [stayMult_vmap_eq_sum, stayMult, component_preimage G' G c h R']

end PricedGrammars
