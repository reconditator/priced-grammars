/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.GrammarProduct
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# The charge of a product, and the product of a grammar with itself

The product of two grammars along a synchronisation charges a pair production the pair surcharge
`1 + cost(p₁) + cost(p₂)`, so its step charge `1 + surcharge` is the sum of the factors' step
charges, and the accumulated step charge of a derivation of the product is the sum of the
accumulated step charges of its two projections. A family that charges a production from its
surcharge and its reference count charges a pair production from the pair surcharge and the common
reference count of its factors.

Along the identity synchronisation the product of a grammar with itself is the grammar again, up to
renaming, with every surcharge `κ` read as `1 + 2κ`: its step charge is twice the grammar's, and
since the pricing does not see a positive rescaling of the charge, the product prices exactly as
the grammar at every share vector. A naming-invariant family that ignores the surcharge charges the
product as the grammar, and prices it as the grammar too.

## Main results

* `Synchronization.stepCharge_product`, `Synchronization.derivCharge_stepCharge_product` — the
  step charge adds, and the accumulated step charge of a derivation of the product is the sum of
  its projections'.
* `Synchronization.familyCharge_product_eq`, `Synchronization.sum_mult_product_fst_eq_snd` — a
  family charging from the surcharge and the reference count charges a pair production from the pair
  data; the two factors have one reference count.
* `Synchronization.diag_not_isProductRefused`, `Synchronization.diagProductIso` — the product of a
  productive grammar with itself along the identity synchronisation is not refused at any diagonal
  start pair, and at `(s, s)` it is isomorphic to the grammar when the grammar is also
  preconditioned at `s`.
* `Synchronization.diag_product_theory` — the self-product of an admissible grammar: the
  isomorphism, the surcharge `1 + 2κ`, the doubled step charge, the pricing at the step charge, and
  the charge and pricing of a naming-invariant family that ignores the surcharge.

## Modeling decisions

* **Surcharge-free families.** "A family that reads no production data" is a naming-invariant
  family whose charge of a skeleton does not change when the surcharge field is replaced.
* **Pricing through the isomorphism.** A share vector of the product is pulled back to the grammar
  along the isomorphism; the pricing of the product at a production is compared with the pricing
  of the grammar at the corresponding production.

## Scope

The self-product is treated at an admissible grammar (productive, preconditioned at its
start). A family that does read the surcharge sees the doubled data; nothing is claimed for it.

## Tags

product of grammars, synchronisation, step charge, accumulated charge, isomorphism, naming
invariance
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

namespace Synchronization

section Charge

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂}

/-- **The step charge of a pair production is the sum of its factors' step charges.** Here the
product is not refused at the start pair `(s₁, s₂)`. -/
theorem stepCharge_product (sy : Synchronization G₁ G₂) (s₁ : V₁) (s₂ : V₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) (e : (sy.product s₁ s₂ hnr).Production x) :
    (sy.product s₁ s₂ hnr).stepCharge x e =
      G₁.stepCharge x.1.1 e.1.1 + G₂.stepCharge x.1.2 e.1.2 :=
  sy.stepCharge_pairGraph x.1 e.1

/-- **The accumulated step charge of a derivation of an unrefused product from its start is the sum
of the accumulated step charges of its two projections.** -/
theorem derivCharge_stepCharge_product (sy : Synchronization G₁ G₂) (s₁ : V₁) (s₂ : V₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (τ : (sy.product s₁ s₂ hnr).Derivation (sy.productStart s₁ s₂ hnr)) :
    BlockLift.derivCharge (sy.product s₁ s₂ hnr).stepCharge τ =
      BlockLift.derivCharge G₁.stepCharge
          ((sy.fstCoarsening s₁ s₂ hnr).forget
            (sy.productStart s₁ s₂ hnr) τ) +
        BlockLift.derivCharge G₂.stepCharge
          ((sy.sndCoarsening s₁ s₂ hnr).forget
            (sy.productStart s₁ s₂ hnr) τ) := by
  rw [Coarsening.derivCharge_forget, Coarsening.derivCharge_forget, ← BlockLift.derivCharge_add]
  congr 1
  funext R p
  exact sy.stepCharge_product s₁ s₂ hnr R p

/-- **The two factors of a pair production have the same reference count.** Here the product is not
refused at the start pair `(s₁, s₂)`. -/
theorem sum_mult_product_fst_eq_snd (sy : Synchronization G₁ G₂) (s₁ : V₁) (s₂ : V₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) (e : (sy.product s₁ s₂ hnr).Production x) :
    ∑ S, G₁.mult x.1.1 e.1.1 S = ∑ S, G₂.mult x.1.2 e.1.2 S :=
  (sy.sum_pairGraph_mult x.1 e.1).symm.trans (sy.sum_pairGraph_mult_snd x.1 e.1
    ((sy.pairGraph.mem_keptProductiveMask sy.pairedKept).1 e.2).1)

/-- **A family reading the surcharge and the reference count charges a pair production through its
factors**: a family that charges a production from its surcharge and its reference count through `φ`
charges a pair production `φ` of the pair surcharge `1 + cost(p₁) + cost(p₂)` and of the reference
count of its first production. Here the product is not refused at the start pair `(s₁, s₂)`. -/
theorem familyCharge_product_eq (sy : Synchronization G₁ G₂) (s₁ : V₁) (s₂ : V₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (F : CostFamily (sy.ProductRule s₁ s₂ hnr)) (φ : ℝ → ℕ → ℝ)
    (hφ : ∀ (H : Skeleton (sy.ProductRule s₁ s₂ hnr)) (R : sy.ProductRule s₁ s₂ hnr)
      (p : H.Production R), F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (x : sy.ProductRule s₁ s₂ hnr) (e : (sy.product s₁ s₂ hnr).Production x) :
    F.charge (sy.product s₁ s₂ hnr) x e =
      φ (1 + G₁.cost x.1.1 e.1.1 + G₂.cost x.1.2 e.1.2) (∑ S, G₁.mult x.1.1 e.1.1 S) := by
  have hsum :
      ∑ S, (sy.product s₁ s₂ hnr).mult x e S = ∑ S, G₁.mult x.1.1 e.1.1 S := by
    refine Eq.trans ?_ (sy.sum_pairGraph_mult x.1 e.1)
    refine (Finset.sum_coe_sort _ fun T => sy.pairGraph.mult x.1 e.1 T).trans
      (Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_)
    by_contra hm
    exact hT (sy.mem_keptReachSet_of_product_mult s₁ s₂ hnr x e T ⟨0, Nat.pos_of_ne_zero hm⟩)
  rw [hφ, hsum]
  rfl

end Charge

section Diag

variable {V : Type} [Fintype V] (G : Skeleton V)

/-- **The identity synchronisation matches a reference with a reference to the same rule.** -/
theorem diag_refEquiv_get_fst {R₁ R₂ : V} (p₁ : G.Production R₁) (p₂ : G.Production R₂)
    (h : ((Synchronization.diag G).refEquiv p₁ p₂).isSome) (j : G.ChildRef p₁) :
    (((Synchronization.diag G).refEquiv p₁ p₂).get h j).1 = j.1 := by
  have hsig := (isSome_diag_refEquiv_iff G p₁ p₂).1 h
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj hsig
  cases eq_of_heq hp
  have hs := diag_refEquiv_self G p₁
  rw [Option.get_of_eq_some h hs]
  rfl

/-- The child pair of the self pair of a production at a reference, in the pair graph, is the
reference's rule, twice. -/
theorem refPair_diagPair {R : V} (p : G.Production R) (j : G.ChildRef p) :
    (j.1, ((Synchronization.diag G).refEquiv p p).elim R fun σ => (σ j).1) = (j.1, j.1) := by
  rw [diag_refEquiv_self]
  rfl

variable [DecidableEq V]

/-- **The self pair of a production**: a production paired with itself, a pair of productions of
the pair graph of the identity synchronisation. -/
abbrev diagPair {R : V} (p : G.Production R) :
    (Synchronization.diag G).pairGraph.Production (R, R) :=
  (p, p)

/-- The self pair of a production is in the paired family of the identity synchronisation. -/
theorem diagPair_mem_pairedKept {R : V} (p : G.Production R) :
    diagPair G p ∈ (Synchronization.diag G).pairedKept (R, R) := by
  rw [mem_pairedKept, diag_refEquiv_self]
  rfl

/-- The references of the self pair of a production are those of the production, on the
diagonal. -/
theorem pairGraph_mult_diagPair {R : V} (p : G.Production R) (S : V) :
    (Synchronization.diag G).pairGraph.mult (R, R) (diagPair G p) (S, S) = G.mult R p S := by
  change Fintype.card {j : G.ChildRef p //
    (j.1, ((Synchronization.diag G).refEquiv p p).elim R fun σ => (σ j).1) = (S, S)} = _
  have he : {j : G.ChildRef p //
      (j.1, ((Synchronization.diag G).refEquiv p p).elim R fun σ => (σ j).1) = (S, S)}
      ≃ {j : G.ChildRef p // j.1 = S} :=
    Equiv.subtypeEquivRight fun j => by
      rw [refPair_diagPair]
      exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩
  rw [Fintype.card_congr he, Fintype.card_congr (Equiv.sigmaSubtype S), Fintype.card_fin]

/-- The references of the self pair of a production lie on the diagonal. -/
theorem eq_diag_of_pairGraph_mult_ne_zero {R : V} (p : G.Production R) {T : V × V}
    (hT : (Synchronization.diag G).pairGraph.mult (R, R) (diagPair G p) T ≠ 0) :
    ∃ j : G.ChildRef p, T = (j.1, j.1) := by
  classical
  obtain ⟨⟨j, hj⟩⟩ : Nonempty {j : G.ChildRef p //
      (j.1, ((Synchronization.diag G).refEquiv p p).elim R fun σ => (σ j).1) = T} :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hT)
  exact ⟨j, hj.symm.trans (refPair_diagPair G p j)⟩

/-- **A productive rule of a grammar derives within the paired family on the diagonal
of the self-product.** -/
theorem isMaskProductive_diag {R : V} (hR : G.IsProductive R) :
    (Synchronization.diag G).pairGraph.IsMaskProductive (Synchronization.diag G).pairedKept
      (R, R) := by
  induction hR with
  | @step R p _ ih =>
    refine .step (diagPair G p) (diagPair_mem_pairedKept G p) fun T hT => ?_
    obtain ⟨j, rfl⟩ := eq_diag_of_pairGraph_mult_ne_zero G p hT
    exact ih j.1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2.2))

/-- The self pair of a production of a productive grammar is kept by the restriction
along the paired family. -/
theorem diagPair_mem_keptProductiveMask (hprod : G.Productive) {R : V}
    (p : G.Production R) :
    diagPair G p ∈ (Synchronization.diag G).pairGraph.keptProductiveMask
      (Synchronization.diag G).pairedKept (R, R) := by
  refine (mem_keptProductiveMask _ _).2 ⟨diagPair_mem_pairedKept G p, fun T hT => ?_⟩
  obtain ⟨j, rfl⟩ := eq_diag_of_pairGraph_mult_ne_zero G p hT
  exact isMaskProductive_diag G (hprod j.1)

/-- **The self-product of a productive grammar is not refused** at any diagonal start
pair: the start pair derives. -/
theorem diag_not_isProductRefused (hprod : G.Productive) (s : V) :
    ¬ (Synchronization.diag G).IsProductRefused s s :=
  fun h => h (isMaskProductive_diag G (hprod s))

/-- **The diagonal of a reachable rule is a rule of the self-product**: in a productive
grammar, a rule reachable from `s` gives a pair `(R, R)` reachable from `(s, s)` in the
restriction of the pair graph along the paired family. -/
theorem mem_keptReachSet_diag (hprod : G.Productive) {s R : V} (h : G.Reach s R) :
    (R, R) ∈ (Synchronization.diag G).pairGraph.keptReachSet (Synchronization.diag G).pairedKept
      (s, s) (isMaskProductive_diag G (hprod s)) := by
  induction h with
  | refl => exact ((Synchronization.diag G).pairGraph.mem_keptReachSet _ _).2 .refl
  | @step T S _ q _ hm ih =>
    refine ((Synchronization.diag G).pairGraph.mem_keptReachSet _ _).2
      (CountFlow.UsedReaches.step
        (((Synchronization.diag G).pairGraph.mem_keptReachSet _ _).1 ih) (diagPair G q)
        (diagPair_mem_keptProductiveMask G hprod q) ?_)
    exact fun h0 => hm ((pairGraph_mult_diagPair G q S).symm.trans h0)

/-- **A pair of productions of the identity synchronisation's paired family, at a diagonal pair of
rules `(R, R)`, pairs a production with itself.** -/
theorem fst_eq_snd_of_diag_production {R : V}
    (y : (Synchronization.diag G).pairGraph.Production (R, R))
    (hy : y ∈ (Synchronization.diag G).pairedKept (R, R)) : y.1 = y.2 := by
  have hsig := (isSome_diag_refEquiv_iff G y.1 y.2).1 ((mem_pairedKept _ y).1 hy)
  exact eq_of_heq (Sigma.mk.inj hsig).2

/-- **The rules of the self-product lie on the diagonal.** Here the start pair `(s, s)` derives
within the paired family of the identity synchronisation. -/
theorem eq_of_mem_keptReachSet_diag {s : V} {x : V × V}
    (hs : (Synchronization.diag G).pairGraph.IsMaskProductive (Synchronization.diag G).pairedKept
      (s, s))
    (hx : x ∈ (Synchronization.diag G).pairGraph.keptReachSet (Synchronization.diag G).pairedKept
      (s, s) hs) :
    x.1 = x.2 := by
  have h := ((Synchronization.diag G).pairGraph.mem_keptReachSet _ _).1 hx
  induction h with
  | refl => rfl
  | @step T S _ q hq hm _ =>
    have hk := ((mem_pairedKept _ q).1 ((mem_keptProductiveMask _ _).1 hq).1)
    obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hm)
    rw [← hj]
    exact ((Synchronization.diag G).elim_refEquiv_eq_pairRef (R := T) q hk T.2 j).trans
      (diag_refEquiv_get_fst G q.1 q.2 hk j) |>.symm

/-- **The self-product is the grammar, up to renaming**: for a productive grammar
preconditioned at `s`, the product with itself along the identity synchronisation, at `(s, s)`, is
isomorphic to the grammar, a rule `R` going to `(R, R)` and a production `p` to `(p, p)`. -/
noncomputable def diagProductIso (s : V) (hprod : G.Productive)
    (hpre : G.IsPreconditioned s) :
    GrammarIso.Iso G
      ((Synchronization.diag G).product s s (diag_not_isProductRefused G hprod s)) where
  vmap := Equiv.ofBijective
    (fun R => (⟨(R, R), mem_keptReachSet_diag G hprod (hpre R)⟩ :
      (Synchronization.diag G).ProductRule s s (diag_not_isProductRefused G hprod s)))
    ⟨fun _ _ h => congrArg Prod.fst (congrArg Subtype.val h), fun x =>
      ⟨x.1.1, Subtype.ext (Prod.ext rfl (eq_of_mem_keptReachSet_diag G _ x.2))⟩⟩
  emap _ :=
    { toFun := fun p => ⟨diagPair G p, diagPair_mem_keptProductiveMask G hprod p⟩
      invFun := fun y => y.1.1
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext rfl
        (fst_eq_snd_of_diag_production G y.1 ((mem_keptProductiveMask _ _).1 y.2).1)) }
  mult_eq _ p S := pairGraph_mult_diagPair G p S

/-- The self-product isomorphism on rules. Here the grammar `G` is productive and preconditioned at
`s`. -/
@[simp]
theorem diagProductIso_vmap (s : V) (hprod : G.Productive)
    (hpre : G.IsPreconditioned s) (R : V) :
    ((diagProductIso G s hprod hpre).vmap R).1 = (R, R) :=
  rfl

/-- The self-product isomorphism on productions. Here the grammar `G` is productive and
preconditioned at `s`. -/
@[simp]
theorem diagProductIso_emap (s : V) (hprod : G.Productive)
    (hpre : G.IsPreconditioned s) (R : V) (p : G.Production R) :
    ((diagProductIso G s hprod hpre).emap R p).1 = (p, p) :=
  rfl

/-- **The self-product prices as the grammar**: for an admissible grammar, the product with
itself along the identity synchronisation is isomorphic to it, the start going to the start pair;
each surcharge `κ` is read as `1 + 2κ` and the step charge is doubled; at every share vector of
the product the pricing at its step charge is, production by production, the grammar's pricing
at its step charge at the pulled-back share vector; and a naming-invariant family whose charge
ignores the surcharge charges the product as the grammar and prices it as the grammar. -/
theorem diag_product_theory (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ e : GrammarIso.Iso G ((Synchronization.diag G).product s s
        (diag_not_isProductRefused G hadm.productive s)),
      e.vmap s = (Synchronization.diag G).productStart s s
        (diag_not_isProductRefused G hadm.productive s) ∧
      (∀ (R : V) (p : G.Production R),
        ((Synchronization.diag G).product s s
            (diag_not_isProductRefused G hadm.productive s)).cost
            (e.vmap R) (e.emap R p) =
          1 + 2 * G.cost R p) ∧
      (∀ (R : V) (p : G.Production R),
        ((Synchronization.diag G).product s s
            (diag_not_isProductRefused G hadm.productive s)).stepCharge
            (e.vmap R) (e.emap R p) =
          2 * G.stepCharge R p) ∧
      (∀ m : ((Synchronization.diag G).product s s
            (diag_not_isProductRefused G hadm.productive s)).ProdFun,
        ((Synchronization.diag G).product s s
            (diag_not_isProductRefused G hadm.productive s)).IsShareVector m →
        ∀ (R : V) (p : G.Production R),
          ((Synchronization.diag G).product s s
              (diag_not_isProductRefused G hadm.productive s)).chart
              ((Synchronization.diag G).product s s
                (diag_not_isProductRefused G hadm.productive s)).stepCharge
              m (e.vmap R) (e.emap R p) =
            G.chart G.stepCharge (fun R p => m (e.vmap R) (e.emap R p)) R p) ∧
      ∀ 𝓕 : UniformCostFamily.{0}, 𝓕.IsNamingInvariant →
        (∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W)
            (c : ∀ R, H.Production R → ℝ) (hc : ∀ R p, 0 ≤ c R p),
          (𝓕.family W).charge { H with cost := c, cost_nonneg := hc } =
            (𝓕.family W).charge H) →
        (∀ (R : V) (p : G.Production R),
          (𝓕.family _).charge ((Synchronization.diag G).product s s
              (diag_not_isProductRefused G hadm.productive s))
              (e.vmap R) (e.emap R p) =
            (𝓕.family V).charge G R p) ∧
        ∀ m : ((Synchronization.diag G).product s s
            (diag_not_isProductRefused G hadm.productive s)).ProdFun,
          ((Synchronization.diag G).product s s
              (diag_not_isProductRefused G hadm.productive s)).IsShareVector m →
          ∀ (R : V) (p : G.Production R),
            ((Synchronization.diag G).product s s
                (diag_not_isProductRefused G hadm.productive s)).chart
                ((𝓕.family _).charge ((Synchronization.diag G).product s s
                  (diag_not_isProductRefused G hadm.productive s))) m
                (e.vmap R) (e.emap R p) =
              G.chart ((𝓕.family V).charge G) (fun R p => m (e.vmap R) (e.emap R p)) R p := by
  set P := (Synchronization.diag G).product s s
    (diag_not_isProductRefused G hadm.productive s) with hP
  set e := diagProductIso G s hadm.productive hadm.preconditioned with he
  have hcost : ∀ (R : V) (p : G.Production R), P.cost (e.vmap R) (e.emap R p) = 1 + 2 * G.cost R p
      := by
    intro R p
    change 1 + G.cost R p + G.cost R p = 1 + 2 * G.cost R p
    ring
  have hstep : ∀ (R : V) (p : G.Production R),
      P.stepCharge (e.vmap R) (e.emap R p) = 2 * G.stepCharge R p := by
    intro R p
    change 1 + (1 + G.cost R p + G.cost R p) = 2 * (1 + G.cost R p)
    ring
  have hcomap : ∀ (γ' m : P.ProdFun) (R : V) (p : G.Production R),
      G.chart (fun u q => γ' (e.vmap u) (e.emap u q)) (fun u q => m (e.vmap u) (e.emap u q)) R p
        = P.chart γ' m (e.vmap R) (e.emap R p) :=
    fun γ' m R p => chart_comap e.vmap.injective (fun u q v => e.mult_eq u q v)
      (fun _ _ T _ => e.vmap.surjective T) γ' m R p
  refine ⟨e, rfl, hcost, hstep, fun m _ R p => ?_, fun 𝓕 hni hcf => ?_⟩
  · rw [← hcomap]
    have h2 : (fun u q => P.stepCharge (e.vmap u) (e.emap u q)) = (2 : ℝ) • G.stepCharge := by
      funext u q
      rw [hstep]
      rfl
    rw [h2, ChargeRescale.chart_smul G _ _ two_pos]
  · set c : ∀ x, P.Production x → ℝ := fun x q => (P.cost x q - 1) / 2 with hcdef
    have hc : ∀ x q, 0 ≤ c x q := by
      intro x q
      have h₁ := G.cost_nonneg x.1.1 q.1.1
      have h₂ := G.cost_nonneg x.1.2 q.1.2
      change 0 ≤ (1 + G.cost x.1.1 q.1.1 + G.cost x.1.2 q.1.2 - 1) / 2
      exact div_nonneg (by linarith) two_pos.le
    let hsk : G.SkeletonIso { P with cost := c, cost_nonneg := hc } s
        ((Synchronization.diag G).productStart s s
          (diag_not_isProductRefused G hadm.productive s)) :=
      ⟨e.vmap, rfl, e.emap, e.mult_eq, fun R p => by
        change (1 + G.cost R p + G.cost R p - 1) / 2 = G.cost R p
        ring⟩
    have hfam : ∀ (R : V) (p : G.Production R),
        (𝓕.family _).charge P (e.vmap R) (e.emap R p) = (𝓕.family V).charge G R p := by
      intro R p
      rw [← hcf _ P c hc]
      exact hni V _ G _ s _ hadm.productive
        (hsk.productive hadm.productive) hsk R p
    refine ⟨hfam, fun m _ R p => ?_⟩
    rw [← hcomap]
    congr 1
    funext u q
    exact hfam u q

end Diag

end Synchronization

end Skeleton

end PricedGrammars
