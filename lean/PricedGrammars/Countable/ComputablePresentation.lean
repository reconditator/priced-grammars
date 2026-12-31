/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
public import PricedGrammars.Classical.Computability.FractionCode
public import PricedGrammars.Countable.PricingSystem
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.BigOperators.Fin
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Data.FinsuppList

/-!
# Computable presentations of countable skeletons

A computable presentation lists, for every rule of a countable skeleton on a coded rule type, the
references of its productions, each as the list of the rules it references, by a computable
function. The object is stated for a family of skeletons over a coded parameter, so that every
statement made from it is uniform in the parameter; one skeleton is the family over `Unit`. On a
presentation the sums that define the charged operator and the tree system are finite list sums, a
charge, shares or the rows of a law are read position by position through fraction codes, and
productivity of a rule is recursively enumerable.

## Main definitions

* `CountableSkeleton.ComputablePresentation` — the presentation of a family `G : α → _`: the
  lists `refLists a R`, computable jointly in `(a, R)`; the equivalence `prodEquiv a R` of the
  productions of `R` in `G a` with the positions of `refLists a R`; and `mult_eq`, the references of
  a production as the sum of the references on its list.
* `CountableSkeleton.ComputablePresentation.prodRefList` — the list of references of a production.
* `CountableSkeleton.ComputablePresentation.comp` — the presentation of a family reindexed along a
  computable map of parameters.
* `CountableSkeleton.ComputablePresentation.IsComputableRow` — a function on productions whose
  values are named by fraction codes computable in the parameter, the rule and the position.

## Main results

* `CountableSkeleton.ComputablePresentation.hasFiniteProductions`: every skeleton of a presented
  family has finitely many productions at every rule.
  `CountableSkeleton.ComputablePresentation.mult_apply`,
  `CountableSkeleton.ComputablePresentation.mult_ne_zero_iff`: the reference multiset counts the
  entries of the list of references, and references exactly its entries.
* `CountableSkeleton.ComputablePresentation.tsum_eq_sum_range`: a sum over the productions of a
  rule, of a summand read through the position, is a list sum over the positions.
  `CountableSkeleton.ComputablePresentation.sum_support_mult_mul`,
  `CountableSkeleton.ComputablePresentation.prodCharge_eq`,
  `CountableSkeleton.ComputablePresentation.prod_mult_pow`: the sum and the product over a
  production's references are the list sum and the list product along the list of references.
* `CountableSkeleton.ComputablePresentation.isComputableRow_const`,
  `CountableSkeleton.ComputablePresentation.isComputableRow_unitCharge`: a row with one value
  named by a fraction code, and the unit charge, are computable rows of every presentation.
* `CountableSkeleton.ComputablePresentation.chargedPhiAtShares_eq_sum_range`: one application of
  the charged operator as a list expression, for a charge and shares whose values are read from
  fraction codes at the positions.
  `CountableSkeleton.ComputablePresentation.generatingMap_eq_sum_range`: the same for the tree
  system of rows read from fraction codes. Both hold at every vector in `[0, ∞]^V`, with no
  positivity assumed.
* `CountableSkeleton.ComputablePresentation.computablePred_mem_prodStage`: membership of a rule in
  a stage of the productive rules is a computable predicate of the parameter, the stage and the
  rule. `CountableSkeleton.ComputablePresentation.rePred_isProductive`: the pairs of a parameter
  `a` and a rule productive in `G a` form a recursively enumerable predicate.

## Modeling decisions

* **A family, not one skeleton.** Joint computability in the parameter is a property of the
  family, so the family is the object. The parameter and the rules are of any `Primcodable`
  types.
* **References as lists.** A production's references are the list of the rules it references, a rule
  once per reference, and `mult_eq` states the skeleton's finitely supported reference multiset as
  the sum of the singles of the list. No equality on the rule type enters the definition; for any
  decidable equality the reference multiset is the count of the list (`mult_apply`).
* **Productions as positions.** The productions of a rule are identified with the positions
  `Fin (rows a R).length` by an equivalence that is data of the presentation; a presentation is
  therefore data, and "has a computable presentation" is `Nonempty`.
* **Rows read through codes.** `IsComputableRow` asks for a fraction code at every pair of a rule
  and a position, computable jointly with the parameter; only the positions of productions are
  constrained. The values a row can take are the nonnegative rationals, zero included, and `∞`.
  A charge with values in `ℝ≥0` is read through its coercion to `[0, ∞]`. The presentation reads
  a charge, shares or a law's rows; it forms none of them.

## Scope

* Finitely many productions per rule only: by `hasFiniteProductions` a skeleton with a rule of
  infinitely many productions is in no presented family. Such a rule is presented by
  `CountableSkeleton.EnumeratedPresentation`, where, at computable rows under a charge floor at
  unnormalised shares of share scale at most one, the solved charge is upper semicomputable
  (`CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`) and, under a floor
  given as a computable code and with the share scale upper semicomputable, computable
  (`CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp`).
* Rational data only: the values of an `IsComputableRow` are named by fraction codes; rows whose
  values are computable reals are not treated.
* `IsComputableRow` asserts nothing beyond the codes: no positivity, no normalisation, no finiteness
  of the values.
* The list forms are identities between points of `[0, ∞]`; the computability of the charged
  operator's iterates and of the solved charge is not stated here.
* `rePred_isProductive` is one-sided: nothing is stated about the unproductive rules, and no
  completeness or hardness statement is made.

## Tags

countable skeleton, computable presentation, recursively enumerable, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- A **computable presentation** of a family `G a` of countable skeletons on a coded rule type,
indexed by a coded parameter `a`: a list `refLists a R` of reference lists for every rule `R`, each
being the list of the rules it references (a rule once per reference), computable jointly in the
parameter and the rule; the productions of `R` in `G a` are the positions of the list, and the
reference multiset of a production counts the entries of its list. A single skeleton is presented as
the family over `Unit`. -/
structure ComputablePresentation {α V : Type*} [Primcodable α] [Primcodable V]
    (G : α → CountableSkeleton V) where
  /-- The references of the productions of each rule, in order, each as its list of references. -/
  refLists : α → V → List (List V)
  /-- The list of reference lists is computable jointly in the parameter and the rule. -/
  computable_rows : Computable₂ refLists
  /-- The productions of a rule are the positions of its list of reference lists. -/
  prodEquiv : ∀ a R, (G a).Production R ≃ Fin (refLists a R).length
  /-- The reference multiset of a production is the sum of the references its list names. -/
  mult_eq : ∀ a R p, (G a).mult R p =
    (((refLists a R).get (prodEquiv a R p)).map fun S ↦ Finsupp.single S 1).sum

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (P : ComputablePresentation G)

/-! ### The references of a production as a list -/

/-- The **list of references** of a production in a computable presentation: the entry of the
rule's list of reference lists at the production's position. -/
def prodRefList (a : α) (R : V) (p : (G a).Production R) : List V :=
  (P.refLists a R).get (P.prodEquiv a R p)

variable {a : α} {R : V}

/-- The list of references of a production, read by position with the empty list as default. -/
theorem prodRefList_eq_getD (p : (G a).Production R) :
    P.prodRefList a R p = (P.refLists a R).getD (P.prodEquiv a R p) [] := by
  rw [prodRefList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (P.prodEquiv a R p).isLt,
    Option.getD_some]
  rfl

/-- The reference multiset of a production counts the entries of its list of references. -/
theorem mult_apply [DecidableEq V] (p : (G a).Production R) (S : V) :
    (G a).mult R p S = (P.prodRefList a R p).count S := by
  rw [P.mult_eq, ← Multiset.toFinsupp_coe_list, Multiset.toFinsupp_apply, Multiset.coe_count]
  rfl

/-- A production references exactly the rules on its list of references. -/
theorem mult_ne_zero_iff (p : (G a).Production R) (S : V) :
    (G a).mult R p S ≠ 0 ↔ S ∈ P.prodRefList a R p := by
  classical
  rw [P.mult_apply, ← Nat.pos_iff_ne_zero, List.count_pos_iff]

/-- Every skeleton of a computably presented family has finitely many productions at every rule. -/
theorem hasFiniteProductions (P : ComputablePresentation G) (a : α) : (G a).HasFiniteProductions :=
  fun R ↦ Finite.of_equiv _ (P.prodEquiv a R).symm

/-- Every rule's list of reference lists is nonempty. -/
theorem length_refLists_pos (P : ComputablePresentation G) (a : α) (R : V) :
    0 < (P.refLists a R).length :=
  Fin.pos (P.prodEquiv a R (Classical.arbitrary _))

/-- The presentation of a family reindexed along a computable map of parameters. -/
def comp (P : ComputablePresentation G) {β : Type*} [Primcodable β] {f : β → α}
    (hf : Computable f) :
    ComputablePresentation fun b ↦ G (f b) where
  refLists b R := P.refLists (f b) R
  computable_rows := P.computable_rows.comp (hf.comp Computable.fst) Computable.snd
  prodEquiv b R := P.prodEquiv (f b) R
  mult_eq b R p := P.mult_eq (f b) R p

/-! ### List forms of the sums over a production's references and over a row -/

/-- The sum over a production's references of a vector, each reference counted with its
multiplicity, is the sum of the vector along the production's list of references. -/
theorem sum_support_mult_mul (x : V → ℝ≥0∞) (p : (G a).Production R) :
    ∑ S ∈ ((G a).mult R p).support, ((G a).mult R p S : ℝ≥0∞) * x S =
      ((P.prodRefList a R p).map x).sum := by
  suffices ∀ L : List V, ((L.map fun S ↦ Finsupp.single S (1 : ℕ)).sum).sum
      (fun S k ↦ (k : ℝ≥0∞) * x S) = (L.map x).sum by
    rw [P.mult_eq]
    exact this (P.prodRefList a R p)
  intro L
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp), ih, List.map_cons, List.sum_cons, Nat.cast_one, one_mul]

/-- The production charge is its charge plus the sum of the vector along its
list of references. -/
theorem prodCharge_eq (γ : ∀ R, (G a).Production R → ℝ≥0) (x : V → ℝ≥0∞)
    (p : (G a).Production R) :
    (G a).prodCharge γ x p = γ R p + ((P.prodRefList a R p).map x).sum := by
  rw [prodCharge, P.sum_support_mult_mul]

/-- The product over a production's references of the powers of a vector is the product of the
vector along the production's list of references. -/
theorem prod_mult_pow (s : V → ℝ≥0∞) (p : (G a).Production R) :
    ((G a).mult R p).prod (fun S k ↦ s S ^ k) = ((P.prodRefList a R p).map s).prod := by
  suffices ∀ L : List V, ((L.map fun S ↦ Finsupp.single S (1 : ℕ)).sum).prod
      (fun S k ↦ s S ^ k) = (L.map s).prod by
    rw [P.mult_eq]
    exact this (P.prodRefList a R p)
  intro L
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), ih, List.map_cons, List.prod_cons, pow_one]

/-- A sum over the productions of a rule is the list sum over the positions of the rule's list of
reference lists, for a summand that depends on the production through its position. -/
theorem tsum_eq_sum_range {F : (G a).Production R → ℝ≥0∞} {φ : ℕ → ℝ≥0∞}
    (h : ∀ p, F p = φ (P.prodEquiv a R p)) :
    ∑' p, F p = ((List.range (P.refLists a R).length).map φ).sum := by
  calc ∑' p, F p = ∑' p, φ (P.prodEquiv a R p) := tsum_congr h
    _ = ∑' i : Fin (P.refLists a R).length, φ i := (P.prodEquiv a R).tsum_eq fun i ↦ φ i
    _ = ∑ i : Fin (P.refLists a R).length, φ i := tsum_fintype _
    _ = ((List.finRange (P.refLists a R).length).map fun i : Fin (P.refLists a R).length ↦ φ i).sum
        :=
      Fin.sum_univ_def _
    _ = ((List.range (P.refLists a R).length).map φ).sum := by
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      rfl

/-! ### Rows of fractions -/

/-- A **computable row** on a computable presentation: a function on the productions of every
rule of every skeleton of the family (a charge, shares, the rows of a law) whose value at each
production is named by a fraction code computable jointly in the parameter and the pair of the
rule and the production's position. The values are the nonnegative rationals, `0` included, and
`∞`. Only the positions of productions are read: at a pair of a rule and a position past the end
of the rule's list of reference lists the code is unconstrained. -/
def IsComputableRow (f : ∀ a R, (G a).Production R → ℝ≥0∞) : Prop :=
  ∃ c : α → V × ℕ → FracCode, Computable₂ c ∧
    ∀ a R p, f a R p = ENNReal.ofFracCode (c a (R, P.prodEquiv a R p))

/-- A row with one value, named by a fraction code, at every production is a computable row. -/
theorem isComputableRow_const (q : FracCode) :
    P.IsComputableRow fun _ _ _ ↦ ENNReal.ofFracCode q :=
  ⟨fun _ _ ↦ q, (Computable.const q).to₂, fun _ _ _ ↦ rfl⟩

/-- The unit charge is a computable row of every computable presentation. -/
theorem isComputableRow_unitCharge :
    P.IsComputableRow fun a R p ↦ ((G a).unitCharge R p : ℝ≥0∞) :=
  ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp [unitCharge]⟩

/-- **One application of the charged operator, in list form**: at a charge and shares named by
fraction codes position by position, the charged operator at a rule is the inverse of the list sum,
over the positions of the rule's list of reference lists, of the share divided by the charge plus
the sum of the vector along the reference list. -/
theorem chargedPhiAtShares_eq_sum_range {γ : ∀ a R, (G a).Production R → ℝ≥0}
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} {cγ cm : α → V × ℕ → FracCode}
    (hγ : ∀ a R p, (γ a R p : ℝ≥0∞) = ENNReal.ofFracCode (cγ a (R, P.prodEquiv a R p)))
    (hm : ∀ a R p, m a R p = ENNReal.ofFracCode (cm a (R, P.prodEquiv a R p)))
    (x : V → ℝ≥0∞) (a : α) (R : V) :
    (G a).chargedPhiAtShares (γ a) (m a) x R =
      (((List.range (P.refLists a R).length).map fun i ↦ ENNReal.ofFracCode (cm a (R, i)) /
        (ENNReal.ofFracCode (cγ a (R, i)) + (((P.refLists a R).getD i []).map x).sum)).sum)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine P.tsum_eq_sum_range fun p ↦ ?_
  rw [hm, P.prodCharge_eq, hγ, P.prodRefList_eq_getD]

/-- **One application of the tree system, in list form**: at rows named by fraction codes position
by position, the generating map at a rule is the list sum, over the positions of the rule's list of
reference lists, of the row's value times the product of the vector along the reference list. -/
theorem generatingMap_eq_sum_range {Q : ∀ a R, (G a).Production R → ℝ≥0∞}
    {cQ : α → V × ℕ → FracCode}
    (hQ : ∀ a R p, Q a R p = ENNReal.ofFracCode (cQ a (R, P.prodEquiv a R p)))
    (s : V → ℝ≥0∞) (a : α) (R : V) :
    (G a).generatingMap (Q a) s R =
      ((List.range (P.refLists a R).length).map fun i ↦ ENNReal.ofFracCode (cQ a (R, i)) *
        (((P.refLists a R).getD i []).map s).prod).sum := by
  refine P.tsum_eq_sum_range fun p ↦ ?_
  rw [hQ, P.prod_mult_pow, P.prodRefList_eq_getD]

/-! ### Productivity is recursively enumerable -/

open Computable in
/-- **Membership in the stages is computable** on a computable presentation, jointly in the
parameter, the stage and the rule. -/
theorem computablePred_mem_prodStage (P : ComputablePresentation G) :
    ComputablePred fun q : α × ℕ × V ↦ q.2.2 ∈ (G q.1).prodStage q.2.1 := by
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  let t : α → ℕ → V → Bool := fun a n ↦ Nat.rec (motive := fun _ ↦ V → Bool) (fun _ ↦ false)
    (fun _ ih R ↦ (P.refLists a R).any fun b ↦ b.all ih) n
  have hts : ∀ a n R, t a (n + 1) R = (P.refLists a R).any fun b ↦ b.all (t a n) := fun _ _ _ ↦ rfl
  have hmem : ∀ a n R, t a n R = true ↔ R ∈ (G a).prodStage n := by
    intro a n
    induction n with
    | zero => exact fun R ↦ ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h id⟩
    | succ n ih =>
      intro R
      rw [hts, List.any_eq_true, mem_prodStage_succ]
      constructor
      · rintro ⟨b, hb, hall⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
        refine ⟨(P.prodEquiv a R).symm i, fun S hS ↦ (ih S).1 (List.all_eq_true.1 hall S ?_)⟩
        have hmemS := (P.mult_ne_zero_iff _ S).1 hS
        rwa [prodRefList, Equiv.apply_symm_apply] at hmemS
      · rintro ⟨p, hp⟩
        exact ⟨P.prodRefList a R p, List.get_mem _ _, List.all_eq_true.2 fun S hS ↦
          (ih S).2 (hp S ((P.mult_ne_zero_iff p S).2 hS))⟩
  have hg : Computable₂ fun (a : α) (q : ℕ × V × List (V × Bool)) ↦
      (P.refLists a q.2.1).any fun b ↦ b.all fun S ↦ (q.2.2.lookup S).getD false :=
    (list_any (P.computable_rows.comp fst (fst.comp (snd.comp snd)))
      (list_all (f := fun x : (α × ℕ × V × List (V × Bool)) × List V ↦ x.2) snd
        (option_getD (listLookup.comp snd (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
          (const false)).to₂).to₂).to₂
  have hcomp : Computable₂ fun a (q : ℕ × V) ↦ t a q.1 q.2 :=
    nat_local_rec_graph t (l := fun a R ↦ (P.refLists a R).flatten) (z := fun _ _ ↦ false)
      (Primrec.list_flatten.to_comp.comp P.computable_rows) (const false).to₂ hg
      (fun _ _ ↦ rfl) fun a n R ↦ by
        rw [hts, Bool.eq_iff_iff]
        simp only [List.any_eq_true, List.all_eq_true]
        refine exists_congr fun b ↦ and_congr_right fun hb ↦ forall₂_congr fun S hS ↦ ?_
        rw [List.lookup_graph _ (List.mem_flatten.2 ⟨b, hb, hS⟩)]
        rfl
  classical
  exact (hcomp.of_eq fun q ↦ Bool.eq_iff_iff.2 (by rw [hmem, decide_eq_true_iff])).computablePred

open Computable in
/-- **Productivity is recursively enumerable** on a computable presentation, uniformly in the
parameter: the pairs of a parameter `a` and a rule productive in `G a` are the domain of a
partial recursive function. -/
theorem rePred_isProductive (P : ComputablePresentation G) :
    REPred fun q : α × V ↦ (G q.1).IsProductive q.2 := by
  classical
  have hdec := P.computablePred_mem_prodStage.decide
  have hp : Partrec₂ (fun q n ↦ Part.some (decide (q.2 ∈ (G q.1).prodStage n)) :
      α × V → ℕ →. Bool) :=
    (hdec.comp ((fst.comp fst).pair (snd.pair (snd.comp fst)))).partrec.to₂
  refine (Partrec.rfind hp).dom_re.of_eq fun q ↦ ?_
  refine Nat.rfind_dom.trans ((G q.1).isProductive_iff_exists_mem_prodStage.trans ?_).symm
  exact exists_congr fun n ↦
    ⟨fun h ↦ ⟨Part.mem_some_iff.2 (decide_eq_true h).symm, fun _ ↦ trivial⟩,
      fun h ↦ of_decide_eq_true (Part.mem_some_iff.1 h.1).symm⟩

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
