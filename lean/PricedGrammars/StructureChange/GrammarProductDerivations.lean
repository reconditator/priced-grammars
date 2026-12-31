/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.StructureChange.GrammarProduct
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ProductOfExperts

/-!
# The derivations of a product are the synchronised pairs

Two grammars `G₁` and `G₂` run in lock-step along a synchronisation. A pair of derivations, one
of each grammar, is *synchronised* when they have the same shape: at every node the two
productions are paired by the synchronisation and the children are matched reference by reference.
The product of the two grammars (the pair graph restricted along the paired family at the start
pair) has exactly
these pairs as its derivations: its two projections together are a bijection from its
derivations onto the synchronised pairs.

## Main results

* `Derivation.synced_isMaskProductive` — a synchronised pair of derivations of two grammars
  starts from a pair of rules that derives within the paired family in the pair graph.
* `Synchronization.synced_forget` — the two projections of a derivation of the product are
  synchronised.
* `Synchronization.forget_pair_injective` — a derivation of the product is determined by its two
  projections.
* `Synchronization.exists_forget_eq_of_synced` — every synchronised pair from a rule of the
  product is the pair of projections of a derivation of the product.
* `Synchronization.forget_pair_bijOn` — the pair of projections is a bijection from the
  derivations of the product at any of its rules onto the synchronised pairs there.
* `Synchronization.isProductRefused_iff_not_exists_synced` — the product is refused exactly when
  no synchronised pair of derivations starts from the start pair.
* `Synchronization.product_admissible` — refusal, admissibility at every family with the skeleton
  ticket, and the bijection, together.
* `Synchronization.agreement_eq_tsum_synced` — for proper factor rows, the agreement probability is
  the total mass of the synchronised pairs under the product of the two factor laws.
* `Synchronization.agreement_chart_pos_and_eq_tsum_synced` — the agreement probability of the
  pricings of two admissible grammars at share vectors is positive and is the total mass of the
  synchronised pairs of derivations.

## Modeling decisions

* **Pairs are matched node by node.** A pair of derivations is synchronised when at every node
  the two productions are paired by the synchronisation and the children are matched reference by
  reference.

## Scope

The charges of the product are treated elsewhere. The law results collected here rest on the
product-of-experts results; the bijection is what turns the agreement probability, a total mass
over the product's derivations, into a total mass over synchronised pairs.

## Tags

product of grammars, synchronisation, derivation, bijection, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁}
  {G₂ : Skeleton V₂}

namespace Derivation

/-- Transporting the first derivation along an equality of rules keeps the pair synchronised. -/
theorem synced_relabel_left (sy : Synchronization G₁ G₂) {U S : V₁} (h : U = S)
    (τ₁ : G₁.Derivation U) {R₂ : V₂} (τ₂ : G₂.Derivation R₂) :
    Synced sy (relabel h τ₁) τ₂ ↔ Synced sy τ₁ τ₂ := by
  subst h; rfl

/-- Transporting the second derivation along an equality of rules keeps the pair synchronised. -/
theorem synced_relabel_right (sy : Synchronization G₁ G₂) {R₁ : V₁} (τ₁ : G₁.Derivation R₁)
    {U S : V₂} (h : U = S) (τ₂ : G₂.Derivation U) :
    Synced sy τ₁ (relabel h τ₂) ↔ Synced sy τ₁ τ₂ := by
  subst h; rfl

variable [DecidableEq V₁] [DecidableEq V₂]

/-- **A synchronised pair starts from a mask-productive pair of rules**: a synchronised pair of
derivations from `R₁` and `R₂` shows that `(R₁, R₂)` derives within the paired family in the pair
graph. -/
theorem synced_isMaskProductive (sy : Synchronization G₁ G₂) :
    ∀ {R₁ : V₁} (τ₁ : G₁.Derivation R₁) {R₂ : V₂} (τ₂ : G₂.Derivation R₂),
      Synced sy τ₁ τ₂ → sy.pairGraph.IsMaskProductive sy.pairedKept (R₁, R₂) := by
  intro R₁ τ₁
  induction τ₁ with
  | @node R₁ p₁ ch₁ ih =>
    intro R₂ τ₂ hsy
    cases τ₂ with
    | node p₂ ch₂ =>
      obtain ⟨h, hch⟩ := hsy
      refine .step ((p₁, p₂) : sy.pairGraph.Production (R₁, R₂)) ((sy.mem_pairedKept _).2 h)
        fun T hT => ?_
      obtain ⟨⟨j, hj⟩⟩ : Nonempty {j : G₁.ChildRef p₁ //
          ((j.1, (sy.refEquiv p₁ p₂).elim R₂ fun σ => (σ j).1) : V₁ × V₂) = T} :=
        Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hT)
      subst hj
      rw [sy.elim_refEquiv_eq_pairRef (R := (R₁, R₂)) (p₁, p₂) h]
      exact ih j.1 j.2 _ (hch j)

end Derivation

namespace Synchronization

variable (sy : Synchronization G₁ G₂) [DecidableEq V₁] [DecidableEq V₂] (s₁ : V₁) (s₂ : V₂)

/-- **The two projections of a derivation of the product are synchronised.** Here the product is not
refused. -/
theorem synced_forget (hnr : ¬ sy.IsProductRefused s₁ s₂) :
    ∀ {x : sy.ProductRule s₁ s₂ hnr} (τ : (sy.product s₁ s₂ hnr).Derivation x),
      Derivation.Synced sy ((sy.fstCoarsening s₁ s₂ hnr).forget x τ)
        ((sy.sndCoarsening s₁ s₂ hnr).forget x τ) := by
  intro x τ
  induction τ with
  | @node x e ch ih =>
    rw [Coarsening.forget_node, Coarsening.forget_node]
    refine ⟨sy.isSome_of_product s₁ s₂ hnr x e, fun j => ?_⟩
    simp only
    rw [Derivation.synced_relabel_left, Derivation.synced_relabel_right]
    have key : ∀ a b : Σ S, Fin ((sy.product s₁ s₂ hnr).mult x e S), a = b →
        Derivation.Synced sy ((sy.fstCoarsening s₁ s₂ hnr).forget a.1 (ch a.1 a.2))
          ((sy.sndCoarsening s₁ s₂ hnr).forget b.1 (ch b.1 b.2)) := by
      rintro a _ rfl
      exact ih a.1 a.2
    exact key _ _ (congrArg (sy.productRef s₁ s₂ hnr x e)
      ((sy.pairRef e.1 (sy.isSome_of_product s₁ s₂ hnr x e)).symm_apply_apply j).symm)

/-- **A derivation of the product is determined by its two projections.** Here the product is not
refused. -/
theorem forget_pair_injective (hnr : ¬ sy.IsProductRefused s₁ s₂) :
    ∀ {x : sy.ProductRule s₁ s₂ hnr} (τ τ' : (sy.product s₁ s₂ hnr).Derivation x),
      (sy.fstCoarsening s₁ s₂ hnr).forget x τ = (sy.fstCoarsening s₁ s₂ hnr).forget x τ' →
      (sy.sndCoarsening s₁ s₂ hnr).forget x τ = (sy.sndCoarsening s₁ s₂ hnr).forget x τ' →
      τ = τ' := by
  intro x τ
  induction τ with
  | @node x e ch ih =>
    intro τ' h₁ h₂
    cases τ' with
    | node e' ch' =>
      have he₁ := (Derivation.node.inj h₁).1
      have he₂ := (Derivation.node.inj h₂).1
      have he : e = e' := Subtype.ext (Prod.ext he₁ he₂)
      subst he
      congr 1
      funext S i
      exact ih S i (ch' S i)
        ((sy.fstCoarsening s₁ s₂ hnr).forget_node_child_eq e ch ch' h₁ ⟨S, i⟩)
        ((sy.sndCoarsening s₁ s₂ hnr).forget_node_child_eq e ch ch' h₂ ⟨S, i⟩)

/-- **Every synchronised pair lifts to the product**: a synchronised pair of derivations from a pair
of rules of the product is the pair of projections of a derivation of the product from that pair.
Here the product is not refused. -/
theorem exists_forget_eq_of_synced (hnr : ¬ sy.IsProductRefused s₁ s₂) :
    ∀ {R₁ : V₁} (τ₁ : G₁.Derivation R₁) {R₂ : V₂} (τ₂ : G₂.Derivation R₂),
      Derivation.Synced sy τ₁ τ₂ →
      ∀ hx : (R₁, R₂) ∈ sy.pairGraph.keptReachSet sy.pairedKept (s₁, s₂)
          ((sy.not_isProductRefused_iff s₁ s₂).mp hnr),
        ∃ τ : (sy.product s₁ s₂ hnr).Derivation ⟨(R₁, R₂), hx⟩,
          (sy.fstCoarsening s₁ s₂ hnr).forget _ τ = τ₁ ∧
          (sy.sndCoarsening s₁ s₂ hnr).forget _ τ = τ₂ := by
  intro R₁ τ₁
  induction τ₁ with
  | @node R₁ p₁ ch₁ ih =>
    intro R₂ τ₂ hsy hx
    cases τ₂ with
    | node p₂ ch₂ =>
      obtain ⟨h, hch⟩ := hsy
      set y : sy.pairGraph.Production (R₁, R₂) := (p₁, p₂) with hy
      have hmask : y ∈ sy.pairGraph.keptProductiveMask sy.pairedKept (R₁, R₂) := by
        refine (sy.pairGraph.mem_keptProductiveMask _).2 ⟨(sy.mem_pairedKept _).2 h,
          fun T hT => ?_⟩
        obtain ⟨⟨j, hj⟩⟩ : Nonempty {j : G₁.ChildRef p₁ //
            ((j.1, (sy.refEquiv p₁ p₂).elim R₂ fun σ => (σ j).1) : V₁ × V₂) = T} :=
          Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hT)
        subst hj
        rw [sy.elim_refEquiv_eq_pairRef (R := (R₁, R₂)) y h]
        exact Derivation.synced_isMaskProductive sy _ _ (hch j)
      set x : sy.ProductRule s₁ s₂ hnr := ⟨(R₁, R₂), hx⟩ with hxdef
      set e : (sy.product s₁ s₂ hnr).Production x := ⟨y, hmask⟩ with hedef
      have hval : ∀ j : G₁.ChildRef p₁,
          (sy.refFst y j).1 = ((j.1, (sy.pairRef y h j).1) : V₁ × V₂) := fun j =>
        Prod.ext rfl (sy.elim_refEquiv_eq_pairRef y h _ j)
      have hmem : ∀ j : G₁.ChildRef p₁,
          ((j.1, (sy.pairRef y h j).1) : V₁ × V₂) ∈ sy.pairGraph.keptReachSet sy.pairedKept
            (s₁, s₂) ((sy.not_isProductRefused_iff s₁ s₂).mp hnr) :=
        fun j => hval j ▸ sy.mem_keptReachSet_of_product_mult s₁ s₂ hnr x e _ (sy.refFst y j).2
      choose f hf₁ hf₂ using fun j : G₁.ChildRef p₁ =>
        ih j.1 j.2 (ch₂ (sy.pairRef y h j).1 (sy.pairRef y h j).2) (hch j) (hmem j)
      have hS : ∀ a : Σ S, Fin ((sy.product s₁ s₂ hnr).mult x e S),
          (⟨(((sy.productRef s₁ s₂ hnr x e).symm a).1,
              (sy.pairRef y h ((sy.productRef s₁ s₂ hnr x e).symm a)).1), hmem _⟩ :
            sy.ProductRule s₁ s₂ hnr)
            = a.1 := fun a =>
        (Subtype.ext (hval _).symm).trans
          (congrArg Sigma.fst ((sy.productRef s₁ s₂ hnr x e).apply_symm_apply a))
      refine ⟨.node e fun S i => relabel (hS ⟨S, i⟩)
        (f ((sy.productRef s₁ s₂ hnr x e).symm ⟨S, i⟩)), ?_, ?_⟩
      · rw [Coarsening.forget_node]
        congr 1
        funext S i
        refine (Coarsening.relabel_forget_relabel _ _ _ _).trans ?_
        refine (congrArg (relabel _) (hf₁ _)).trans ?_
        have key : ∀ (jj : G₁.ChildRef p₁) (_ : jj = ⟨S, i⟩) (h' : jj.1 = S),
            relabel h' (ch₁ jj.1 jj.2) = ch₁ S i := by
          rintro _ rfl _; rfl
        exact key _ ((sy.productRef s₁ s₂ hnr x e).symm_apply_apply _) _
      · rw [Coarsening.forget_node]
        congr 1
        funext S i
        refine (Coarsening.relabel_forget_relabel _ _ _ _).trans ?_
        refine (congrArg (relabel _) (hf₂ _)).trans ?_
        have key : ∀ (m : G₂.ChildRef p₂) (_ : m = ⟨S, i⟩) (h' : m.1 = S),
            relabel h' (ch₂ m.1 m.2) = ch₂ S i := by
          rintro _ rfl _; rfl
        exact key _ ((congrArg (sy.pairRef y h)
          ((sy.productRef s₁ s₂ hnr x e).symm_apply_apply ((sy.pairRef y h).symm ⟨S, i⟩))).trans
          ((sy.pairRef y h).apply_symm_apply ⟨S, i⟩)) _

/-- **The two projections together are a bijection onto the synchronised pairs**: at every rule of
the product, the pair of projections maps the derivations of the product bijectively onto the
synchronised pairs of derivations of the two factors. Here the product is not refused. -/
theorem forget_pair_bijOn (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) :
    Set.BijOn
      (fun τ => ((sy.fstCoarsening s₁ s₂ hnr).forget x τ,
          (sy.sndCoarsening s₁ s₂ hnr).forget x τ) :
        (sy.product s₁ s₂ hnr).Derivation x → G₁.Derivation x.1.1 × G₂.Derivation x.1.2)
      Set.univ {τ | Derivation.Synced sy τ.1 τ.2} := by
  refine ⟨fun τ _ => sy.synced_forget s₁ s₂ hnr τ, fun τ _ τ' _ h =>
    sy.forget_pair_injective s₁ s₂ hnr τ τ' (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩
  rintro ⟨τ₁, τ₂⟩ hsy
  obtain ⟨τ, h₁, h₂⟩ := sy.exists_forget_eq_of_synced s₁ s₂ hnr τ₁ τ₂ hsy x.2
  exact ⟨τ, trivial, Prod.ext h₁ h₂⟩

/-- **The product is refused exactly when no synchronised pair starts from the start pair**. -/
theorem isProductRefused_iff_not_exists_synced :
    sy.IsProductRefused s₁ s₂ ↔
      ¬ ∃ (τ₁ : G₁.Derivation s₁) (τ₂ : G₂.Derivation s₂), Derivation.Synced sy τ₁ τ₂ := by
  refine ⟨fun hr ⟨τ₁, τ₂, h⟩ => hr (Derivation.synced_isMaskProductive sy τ₁ τ₂ h),
    fun h => ?_⟩
  by_contra hnr
  have hprod : (sy.product s₁ s₂ hnr).Productive :=
    (restrictToKept_isPreconditioned_productive sy.pairGraph sy.pairedKept
      ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)).2
  obtain ⟨τ⟩ := (sy.product s₁ s₂ hnr).nonempty_derivation_of_isProductive
    (hprod (sy.productStart s₁ s₂ hnr))
  exact h ⟨_, _, sy.synced_forget s₁ s₂ hnr τ⟩

/-- **The product is admissible exactly when a synchronised pair exists, and its derivations are
the synchronised pairs**: the product is refused iff no
synchronised pair of derivations starts from the start pair; otherwise it is
preconditioned at its start and productive, hence an admissible grammar at the charge of every cost
family holding the skeleton ticket on every type of rules, and its two projections together are a
bijection from its derivations onto the synchronised pairs. -/
theorem product_admissible :
    (sy.IsProductRefused s₁ s₂ ↔
      ¬ ∃ (τ₁ : G₁.Derivation s₁) (τ₂ : G₂.Derivation s₂), Derivation.Synced sy τ₁ τ₂) ∧
    ∀ hnr : ¬ sy.IsProductRefused s₁ s₂,
      ((sy.product s₁ s₂ hnr).IsPreconditioned (sy.productStart s₁ s₂ hnr) ∧
        (sy.product s₁ s₂ hnr).Productive) ∧
      (∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
        (sy.product s₁ s₂ hnr).IsAdmissibleGrammar (sy.productStart s₁ s₂ hnr)
          ((𝓕.family _).charge (sy.product s₁ s₂ hnr))) ∧
      Set.BijOn
        (fun τ => ((sy.fstCoarsening s₁ s₂ hnr).forget (sy.productStart s₁ s₂ hnr) τ,
          (sy.sndCoarsening s₁ s₂ hnr).forget (sy.productStart s₁ s₂ hnr) τ) :
          (sy.product s₁ s₂ hnr).Derivation (sy.productStart s₁ s₂ hnr) →
            G₁.Derivation s₁ × G₂.Derivation s₂)
        Set.univ {τ | Derivation.Synced sy τ.1 τ.2} := by
  refine ⟨sy.isProductRefused_iff_not_exists_synced s₁ s₂, fun hnr => ?_⟩
  obtain ⟨h2, h3⟩ := restrictToKept_isPreconditioned_productive sy.pairGraph
    sy.pairedKept ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)
  exact ⟨⟨h2, h3⟩, fun 𝓕 h𝓕 => (h𝓕 _).isAdmissibleGrammar h2 h3,
    sy.forget_pair_bijOn s₁ s₂ hnr (sy.productStart s₁ s₂ hnr)⟩

/-- **The agreement probability is the probability that independent draws are synchronised**:
on an unrefused product, for proper factor rows, `Z(x)` is the
total mass, under the product of the two factor laws, of the synchronised pairs of derivations
from the two rules of `x`. -/
theorem agreement_eq_tsum_synced (hnr : ¬ sy.IsProductRefused s₁ s₂)
    {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (x : sy.ProductRule s₁ s₂ hnr) :
    sy.agreement s₁ s₂ hnr P₁ P₂ x
      = ∑' τ : {τ : G₁.Derivation x.1.1 × G₂.Derivation x.1.2 //
            Derivation.Synced sy τ.1 τ.2},
          τ.1.1.prob P₁ * τ.1.2.prob P₂ := by
  have hb := sy.forget_pair_bijOn s₁ s₂ hnr x
  let f : (sy.product s₁ s₂ hnr).Derivation x →
      {τ : G₁.Derivation x.1.1 × G₂.Derivation x.1.2 // Derivation.Synced sy τ.1 τ.2} :=
    fun τ => ⟨_, hb.mapsTo (Set.mem_univ τ)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun τ τ' h => hb.injOn (Set.mem_univ τ) (Set.mem_univ τ')
      (congrArg Subtype.val h), fun σ => ?_⟩
    obtain ⟨τ, -, hτ⟩ := hb.surjOn σ.2
    exact ⟨τ, Subtype.ext hτ⟩
  rw [sy.agreement_eq_tsum s₁ s₂ hnr hP₁ hP₂ x,
    ← (Equiv.ofBijective f hf).tsum_eq (fun σ => σ.1.1.prob P₁ * σ.1.2.prob P₂)]
  exact tsum_congr fun τ => sy.prob_productProdFun_pairRows s₁ s₂ hnr P₁ P₂ x τ

section

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁} {G₂ : Skeleton V₂}
  (sy : Synchronization G₁ G₂) [DecidableEq V₁] [DecidableEq V₂] (s₁ : V₁) (s₂ : V₂)
  {γ₁ m₁ : G₁.ProdFun} {γ₂ m₂ : G₂.ProdFun}

/-- **The agreement probability of two pricings**: at pricings of admissible grammars, on an
unrefused product, the agreement probability at every product rule is positive and is the total mass
of the synchronised pairs of derivations under the product of the two pricings. Here `m₁` and `m₂`
are share vectors. -/
theorem agreement_chart_pos_and_eq_tsum_synced (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₁ : G₁.IsShareVector m₁)
    (hm₂ : G₂.IsShareVector m₂) (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) :
    0 < sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) x ∧
      sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) x =
        ∑' τ : {τ : G₁.Derivation x.1.1 × G₂.Derivation x.1.2 //
            Derivation.Synced sy τ.1 τ.2},
          τ.1.1.prob (G₁.chart γ₁ m₁) * τ.1.2.prob (G₂.chart γ₂ m₂) := by
  obtain ⟨hp₁, hq₁, -⟩ :=
    ChargedChartBijection.chart_mem hadm₁.productive hadm₁.charge_pos hm₁
  obtain ⟨hp₂, hq₂, -⟩ :=
    ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂
  exact ⟨sy.agreement_pos s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ x,
    sy.agreement_eq_tsum_synced s₁ s₂ hnr hp₁ hp₂ x⟩

end

end Synchronization

end Skeleton

end PricedGrammars
