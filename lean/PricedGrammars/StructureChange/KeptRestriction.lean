/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.StructureChange.SharePolicy

/-!
# The restriction along a kept family

One operation on a skeleton `G`: given a kept family `K` (a finite set of productions at every
rule), a start `s` and the proof that `s` derives within `K`, it returns the grammar on the rules
that derive within `K` and are reached from `s` along kept productions all of whose referenced rules
derive within `K`, each rule with exactly those productions. The restriction is formed only under
the proof that the start derives within the kept family, and every rule of the output keeps a
production; no skeleton with an emptied rule is formed on the way.

## Main results

* `Skeleton.IsMaskProductive` (of `PricedGrammars.Skeleton.Masks`) — a rule derives within the kept
  family; `SupportFamily.isMaskProductive_mono`, and `isMaskProductive_univ_iff`: along every
  production it is `IsProductive`.
* `Skeleton.keptProductiveMask`, `Skeleton.keptReachSet` — the kept productive productions and the
  rules of the restriction; `isMaskProductive_of_mem_keptReachSet`.
* `Skeleton.restrictToKept`, `Skeleton.keptStart` — the restriction along `K` at `s`, and its start.
* `Skeleton.restrictToKept_prod_nonempty` — every rule of the restriction keeps a production.
* `Skeleton.keptProdFun`, `Skeleton.rescaledKeptShares` — a production function of `G` read on the
  restriction, and a share vector of `G` read on it with each row rescaled to the kept productions.
* `Skeleton.restrictToKeptCoarsening` — the restriction coarsens onto `G`;
  `injective_restrictToKeptCoarsening_forget`: reading a derivation of the restriction in `G` is
  injective; `exists_restrictToKeptCoarsening_forget_eq`: a derivation of `G` from a rule of the
  restriction applying only kept productive productions is such a reading.
* `Skeleton.IsMaskProductive` at the start — the start derives within `K`; the restriction is
  refused at a start where it does not.
* `Skeleton.IsMaskRefused`, `isMaskProductive_of_not_isMaskRefused` — the mask's refusal: a rule
  the start reaches through productions of `K` does not derive within `K`; unrefused, the start
  derives within `K`.
* `Skeleton.maskStep` — the mask as one step: the restriction along `K` at `s`, formed when the
  mask is not refused; every rule of its output keeps a production.
* `Skeleton.restrictToKept_isPreconditioned_productive` — a restriction along a kept family
  is preconditioned at its start and productive.
* `Skeleton.isMaskProductive_and_uses_mem_keptProductiveMask` — a derivation applying
  only productions of a kept family derives within it from its root and applies only its kept
  productive productions.
* `Skeleton.prod_pow_restrictToKept_mult` — over the rules of the restriction, a product raised to
  the multiplicities of a production is the product over all rules of `G`.

## Modeling decisions

* A kept family is a `Finset` of productions per rule, as the masks of the library are.
* "Derives within `K`" is an inductive of the same shape as `IsProductive`, the production at every
  node drawn from `K`.
* The rules of the restriction are a subtype of the rules of `G`, its productions at `R` a subtype
  of `G`'s productions at `R`; multiplicities and costs are read in `G`.
* The mask's refusal is stricter than the restriction's: it refuses when ANY rule reached from the
  start along `K` fails to derive within `K`, not only the start; the mask is the restriction
  formed under that refusal, so its output is the restriction itself.

## Scope

This module states the operation, its non-emptiness, its coarsening onto `G` with the injectivity of
reading a derivation, the mask's refusal, that an unrefused mask lets the start derive within the
kept family, the mask as one step, and the charge-free admissibility clauses of the restriction
(preconditioned at its start, productive), which derivations of `G` derive within the kept family,
and the products over the rules of the restriction. The likelihood of a read derivation and the
comparison with the library's other restrictions are not stated here.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

section KeptRestriction

variable {V : Type*} [Fintype V] (G : Skeleton V) (K : ∀ R, Finset (G.Production R))

open Classical in
/-- **The kept productive productions** at `R`: the productions of `K R` all of whose referenced
rules derive within `K`. -/
noncomputable def keptProductiveMask (R : V) : Finset (G.Production R) :=
  (K R).filter fun p => ∀ S, G.mult R p S ≠ 0 → G.IsMaskProductive K S

/-- Membership in the kept productive productions. -/
@[simp]
theorem mem_keptProductiveMask {R : V} {p : G.Production R} :
    p ∈ G.keptProductiveMask K R ↔ p ∈ K R ∧ ∀ S, G.mult R p S ≠ 0 → G.IsMaskProductive K S := by
  classical
  simp [keptProductiveMask]

open Classical in
/-- **The rules of the restriction along `K` at a start `s` that derives within `K`**: the rules
reached from `s` along kept productive productions. -/
noncomputable def keptReachSet (s : V) (_hs : G.IsMaskProductive K s) : Finset V :=
  Finset.univ.filter fun R => CountFlow.UsedReaches G (fun T q => q ∈ G.keptProductiveMask K T) s R

/-- Membership in the rules of the restriction along `K`. Here the start `s` derives within the kept
family `K`. -/
theorem mem_keptReachSet {s : V} (hs : G.IsMaskProductive K s) {R : V} :
    R ∈ G.keptReachSet K s hs ↔
      CountFlow.UsedReaches G (fun T q => q ∈ G.keptProductiveMask K T) s R := by
  classical
  simp [keptReachSet]

/-- Every rule of the restriction along `K`, at a start that derives within `K`, derives within `K`.
-/
theorem isMaskProductive_of_mem_keptReachSet {s : V} (hs : G.IsMaskProductive K s) {R : V}
    (hR : R ∈ G.keptReachSet K s hs) : G.IsMaskProductive K R := by
  have h := (G.mem_keptReachSet K hs).1 hR
  induction h with
  | refl => exact hs
  | step _ q hq hm _ => exact ((G.mem_keptProductiveMask K).1 hq).2 _ hm

/-- **The restriction along the kept family `K` at a start `s` that derives within `K`**: the
rules reached from `s` along kept productive productions, each with those productions, their
multiplicities and costs. It is formed only under the proof that `s` derives within `K`, and every
rule keeps a production (`restrictToKept_prod_nonempty`). -/
noncomputable def restrictToKept (s : V) (hs : G.IsMaskProductive K s) :
    Skeleton {R : V // R ∈ G.keptReachSet K s hs} where
  Production R := {p : G.Production R.1 // p ∈ G.keptProductiveMask K R.1}
  eFin R := FinsetCoe.fintype (G.keptProductiveMask K R.1)
  nonempty R := by
    cases G.isMaskProductive_of_mem_keptReachSet K hs R.2 with
    | step p hp h => exact ⟨⟨p, (G.mem_keptProductiveMask K).2 ⟨hp, h⟩⟩⟩
  mult R p S := G.mult R.1 p.1 S.1
  cost R p := G.cost R.1 p.1
  cost_nonneg R p := G.cost_nonneg R.1 p.1

/-- **Every rule of the restriction along `K` keeps a production.** Here the start `s` derives
within the kept family `K`. -/
theorem restrictToKept_prod_nonempty (s : V) (hs : G.IsMaskProductive K s)
    (R : {R : V // R ∈ G.keptReachSet K s hs}) :
    Nonempty ((G.restrictToKept K s hs).Production R) := by
  cases G.isMaskProductive_of_mem_keptReachSet K hs R.2 with
  | step p hp h => exact ⟨⟨p, (G.mem_keptProductiveMask K).2 ⟨hp, h⟩⟩⟩

/-- The start as a rule of the restriction along `K`. Here the start `s` derives within the kept
family `K`. -/
def keptStart (s : V) (hs : G.IsMaskProductive K s) : {R : V // R ∈ G.keptReachSet K s hs} :=
  ⟨s, (G.mem_keptReachSet K hs).2 .refl⟩

/-- A production function of `G` read on the restriction along `K`: its value at a kept
production is its value at that production of `G`. -/
def keptProdFun (s : V) (hs : G.IsMaskProductive K s) (f : G.ProdFun) :
    (G.restrictToKept K s hs).ProdFun :=
  fun R p => f R.1 p.1

/-- **The keep vector along `K`**: a share vector of `G` read on the restriction along `K`, each row
rescaled to the kept productions. Here the start `s` derives within the kept family `K`. JUNK VALUE:
`0` on a row whose kept values sum to `0`. -/
noncomputable def rescaledKeptShares (s : V) (hs : G.IsMaskProductive K s) (m : G.ProdFun) :
    (G.restrictToKept K s hs).ProdFun :=
  (G.restrictToKept K s hs).rescaleRows (G.keptProdFun K s hs m)

/-- **The restriction along `K` coarsens onto `G`**: a rule to itself, a kept production to itself.
Here the start `s` derives within the kept family `K`. -/
noncomputable def restrictToKeptCoarsening (s : V) (hs : G.IsMaskProductive K s) :
    GrammarCoarsening.Coarsening (G.restrictToKept K s hs) G where
  vmap := Subtype.val
  emap := fun _ p => p.1
  ref := fun R p =>
    { toFun := fun x => ⟨⟨x.1, (G.mem_keptReachSet K hs).2
          (((G.mem_keptReachSet K hs).1 R.2).step p.1 p.2
            fun h0 => (Fin.cast h0 x.2).elim0)⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ref_fst := fun _ _ _ => rfl

/-- **Reading a derivation of the restriction along `K` in `G` is injective** (into `G`'s
derivations; not onto). Here the start `s` derives within the kept family `K`. -/
theorem injective_restrictToKeptCoarsening_forget (s : V) (hs : G.IsMaskProductive K s)
    (R : {R : V // R ∈ G.keptReachSet K s hs}) :
    Function.Injective ((G.restrictToKeptCoarsening K s hs).forget R) :=
  fun a b h => (G.restrictToKeptCoarsening K s hs).forget_inj (fun _ _ _ h => Subtype.ext h) a b h

/-- **A derivation using only kept productive productions is read from the restriction along `K`**:
a derivation of `G` from a rule of the restriction along `K` that applies only kept productive
productions is the reading in `G` of a derivation of the restriction. Here the start `s` derives
within the kept family `K`. -/
theorem exists_restrictToKeptCoarsening_forget_eq (s : V) (hs : G.IsMaskProductive K s) :
    ∀ {R : V} (τ : G.Derivation R) (hR : R ∈ G.keptReachSet K s hs),
      (∀ u ∈ τ.uses, u.2 ∈ G.keptProductiveMask K u.1) →
      ∃ τ' : (G.restrictToKept K s hs).Derivation ⟨R, hR⟩,
        (G.restrictToKeptCoarsening K s hs).forget _ τ' = τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR hA
    have hp : p ∈ G.keptProductiveMask K R := hA ⟨R, p⟩ (Multiset.mem_cons_self _ _)
    have hsub : ∀ S k, ∀ u ∈ (ch S k).uses, u.2 ∈ G.keptProductiveMask K u.1 := fun S k u hu =>
      hA u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨⟨S, k⟩, Finset.mem_univ _, hu⟩))
    have hmem : ∀ S (k : Fin (G.mult R p S)), S ∈ G.keptReachSet K s hs := fun S k =>
      (G.mem_keptReachSet K hs).2 (((G.mem_keptReachSet K hs).1 hR).step p hp
        fun h0 => (Fin.cast h0 k).elim0)
    choose σ hσ using fun S k => ih S k (hmem S k) (hsub S k)
    refine ⟨.node (⟨p, hp⟩ : (G.restrictToKept K s hs).Production ⟨R, hR⟩)
      fun S' k' => σ S'.1 k', ?_⟩
    exact congrArg (Derivation.node p) (funext fun S => funext fun k => hσ S k)

/-- **Along the family of every production, deriving within it is productive.** -/
theorem isMaskProductive_univ_iff {R : V} :
    G.IsMaskProductive (fun _ => Finset.univ) R ↔ G.IsProductive R := by
  constructor
  · intro h
    induction h with
    | step p _ _ ih => exact .step p ih
  · intro h
    induction h with
    | step p _ ih => exact .step p (Finset.mem_univ _) ih

/-- **The mask's refusal**: some rule the start reaches through kept productions does not derive
within the kept family. -/
def IsMaskRefused (s : V) : Prop :=
  ∃ R, CountFlow.UsedReaches G (fun T q => q ∈ K T) s R ∧ ¬ G.IsMaskProductive K R

/-- An unrefused mask lets the start derive within the kept family. -/
theorem isMaskProductive_of_not_isMaskRefused {s : V} (h : ¬ G.IsMaskRefused K s) :
    G.IsMaskProductive K s :=
  by_contra fun hs => h ⟨s, .refl, hs⟩

/-- **The mask as one step**: keep the productions of `K`, prune the rules no longer reached; the
restriction along the kept family at `s`, formed when the mask is not refused. -/
noncomputable abbrev maskStep (s : V) (h : ¬ G.IsMaskRefused K s) :
    Skeleton {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)} :=
  G.restrictToKept K s (G.isMaskProductive_of_not_isMaskRefused K h)

end KeptRestriction

/-! ### The restriction along a kept family is admissible as a skeleton -/

/-- **A restriction along a kept family is preconditioned at its start and productive.** Here the
start derives within the kept family. -/
theorem restrictToKept_isPreconditioned_productive {W : Type*} [Fintype W]
    (H : Skeleton W) (A : ∀ R, Finset (H.Production R)) {r : W} (hr : H.IsMaskProductive A r) :
    (H.restrictToKept A r hr).IsPreconditioned (H.keptStart A r hr) ∧
      (H.restrictToKept A r hr).Productive := by
  have hgen : ∀ R : W, H.IsMaskProductive A R → ∀ hR : R ∈ H.keptReachSet A r hr,
      (H.restrictToKept A r hr).IsProductive ⟨R, hR⟩ := by
    intro R h
    induction h with
    | @step R p hp hch ih =>
      intro hR
      have hpm : p ∈ H.keptProductiveMask A R := (H.mem_keptProductiveMask A).2 ⟨hp, hch⟩
      exact .step (⟨p, hpm⟩ : (H.restrictToKept A r hr).Production ⟨R, hR⟩) fun S hm =>
        ih S.1 hm S.2
  have hgen' : ∀ R : {R : W // R ∈ H.keptReachSet A r hr},
      (H.restrictToKept A r hr).IsProductive R := fun R =>
    hgen R.1 (H.isMaskProductive_of_mem_keptReachSet A hr R.2) R.2
  have key : ∀ R : W, CountFlow.UsedReaches H (fun T q => q ∈ H.keptProductiveMask A T) r R →
      ∀ hR : R ∈ H.keptReachSet A r hr,
        (H.restrictToKept A r hr).Reach (H.keptStart A r hr) ⟨R, hR⟩ := by
    intro R h
    induction h with
    | refl => intro _; exact .refl
    | @step T S hT q hq hm ih =>
      intro _
      exact .step (ih ((H.mem_keptReachSet A hr).2 hT)) ⟨q, hq⟩ trivial hm
  exact ⟨fun R => key R.1 ((H.mem_keptReachSet A hr).1 R.2) R.2,
    hgen'⟩

/-- **A derivation through a kept family applies only kept productive productions**: a derivation
of `G` that applies only productions of `K` derives within `K` from its root, and
every production it applies is a kept productive production. -/
theorem isMaskProductive_and_uses_mem_keptProductiveMask {V : Type*} [Fintype V]
    {G : Skeleton V} (K : ∀ R, Finset (G.Production R)) :
    ∀ {R : V} (τ : G.Derivation R), (∀ u ∈ τ.uses, u.2 ∈ K u.1) →
      G.IsMaskProductive K R ∧ ∀ u ∈ τ.uses, u.2 ∈ G.keptProductiveMask K u.1 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hK
    have hp : p ∈ K R := hK ⟨R, p⟩ (Multiset.mem_cons_self _ _)
    have hsub : ∀ S k, ∀ u ∈ (ch S k).uses, u.2 ∈ K u.1 := fun S k u hu =>
      hK u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨⟨S, k⟩, Finset.mem_univ _, hu⟩))
    have hch : ∀ S, G.mult R p S ≠ 0 → G.IsMaskProductive K S := fun S hS => by
      obtain ⟨k⟩ : Nonempty (Fin (G.mult R p S)) :=
        Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hS)
      exact (ih S k (hsub S k)).1
    refine ⟨.step p hp hch, fun u hu => ?_⟩
    rw [Derivation.uses, Multiset.mem_cons] at hu
    rcases hu with rfl | hu
    · exact (G.mem_keptProductiveMask K).2 ⟨hp, hch⟩
    · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.1 hu
      exact (ih c.1 c.2 (hsub c.1 c.2)).2 u hc

/-- Over the rules of the restriction along a kept family `K` at a start `r` that derives within
`K`, the product of a function of the ambient rule raised to the multiplicities of a production is
the product over all ambient rules: a kept productive production of a rule of the restriction
references only rules of the restriction. -/
theorem prod_pow_restrictToKept_mult {W : Type*} [Fintype W] (H : Skeleton W) (r : W)
    {M : Type*} [CommMonoid M] (K : ∀ R, Finset (H.Production R))
    (hr : H.IsMaskProductive K r) (R : {R : W // R ∈ H.keptReachSet K r hr})
    (e : (H.restrictToKept K r hr).Production R) (F : W → M) :
    ∏ S, F S.1 ^ (H.restrictToKept K r hr).mult R e S = ∏ y, F y ^ H.mult R.1 e.1 y := by
  classical
  change ∏ S : {y // y ∈ H.keptReachSet K r hr}, F S.1 ^ H.mult R.1 e.1 S.1 = _
  rw [Finset.prod_coe_sort (H.keptReachSet K r hr) (fun y => F y ^ H.mult R.1 e.1 y)]
  refine Finset.prod_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hm : H.mult R.1 e.1 y = 0
  · rw [hm, pow_zero]
  · exact absurd ((H.mem_keptReachSet K hr).2
      (CountFlow.UsedReaches.step ((H.mem_keptReachSet K hr).1 R.2) e.1 e.2 hm)) hy

end Skeleton

end PricedGrammars
