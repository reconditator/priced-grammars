/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Computability.LocalRecursion

/-!
# The tree system on a computable presentation

On a computable presentation of a family of countable skeletons, with rows read through fraction
codes, the iterates of the tree system from a start vector named by computable fraction codes are
named by fraction codes computable jointly in the parameter, the number of iterations and the
rule. The `k`-th iterate from zero at a rule is the mass of the derivations from that rule of
height at most `k`, so these masses are a computable family of fractions, and the tree
total, their supremum, is lower semicomputable as a family in the parameter and the rule.

## Main results

* `CountableSkeleton.ComputablePresentation.exists_computable_iterate_generatingMap`: for rows
  `Q` that are a computable row and a start vector named by fraction codes computable in the
  parameter and the rule, there are fraction codes `c a (k, R)`, computable jointly in the
  parameter `a` and the pair `(k, R)`, that name the `k`-th iterate of the tree system of `Q a`
  on `G a` at the rule `R`. The only hypothesis on the rows is that they are read through codes:
  no sum of a row is bounded, and the values `0` and `∞` are allowed.
* `CountableSkeleton.ComputablePresentation.exists_computable_heightMass`: from zero, such codes
  name the mass of the derivations of height at most `k`.
  `CountableSkeleton.ComputablePresentation.isComputable_heightMass`: these masses are a computable
  family of points of `[0, ∞]`, uniformly in the parameter, the height and the rule.
* `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_extinctionVector`: the tree
  total of rows that are a computable row is lower semicomputable as a family in the parameter
  and the rule, under the same single hypothesis.

## Modeling decisions

* **The rows are read.** The rows `Q a R p` are given, and
  `ComputablePresentation.IsComputableRow` reads their values position by position through
  fraction codes; nothing here forms a row. For the rows of a law the mass of the derivations of
  height at most `k` is the probability that a derivation has height at most `k`, and the
  tree total is the finishing probability.
* **Any rows in `[0, ∞]`.** The tree system, the masses of bounded height and the tree total
  are defined for every row function with values in `[0, ∞]`, and the statements are made at that
  width: the code of an iterate is built from the row's codes by products along the lists of
  references and a sum over the positions, with the conventions of `[0, ∞]` (`0 * ∞ = 0`), so
  neither a row sum of at most one nor finiteness of the values is used.
* **A family.** As for the presentation itself, the statements are about a family over a coded
  parameter, and the codes are computable jointly with it; one skeleton is the family over `Unit`.
* **The recursion reads listed rules.** The code of the iterate `k + 1` at a rule reads the codes
  of the iterate `k` at the rules on the rule's lists of references, which the presentation lists
  by a computable, not necessarily primitive recursive, function. The product along a list of
  references is `FracCode.prod`.

## Scope

* Rational data only: the rows are named by fraction codes; rows whose values are computable
  reals are not treated.
* One-sided: the tree total is shown lower semicomputable. Nothing is stated about upper
  semicomputability, about deciding whether it equals one, or about any level of the arithmetical
  hierarchy.
* The masses of bounded height and the tree total are the iterates from zero and their
  supremum; for another start the iterates are named by codes and no limit of them is treated.
* Finitely many productions at every rule only, as for every presented family.

## Tags

countable skeleton, computable presentation, tree system, finishing probability, lower
semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (P : ComputablePresentation G) {Q : ∀ a R, (G a).Production R → ℝ≥0∞}

/-! ### The iterates of the tree system -/

open Computable in
/-- **The iterates of the tree system are a computable family of fractions.** On a computable
presentation, for rows read through fraction codes, the value at a rule of the `k`-th iterate of
the tree system, from a start vector named by computable fraction codes, is named by a fraction
code computable jointly in the parameter, `k` and the rule. Nothing is asked of the rows beyond
their codes. -/
theorem exists_computable_iterate_generatingMap (hQ : P.IsComputableRow Q)
    {x₀ : α → V → ℝ≥0∞} {c₀ : α → V → FracCode} (hc₀ : Computable₂ c₀)
    (hx₀ : ∀ a R, x₀ a R = ENNReal.ofFracCode (c₀ a R)) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧
      ∀ a k R, ENNReal.ofFracCode (c a (k, R)) = ((G a).generatingMap (Q a))^[k] (x₀ a) R := by
  obtain ⟨cQ, hcQ, hQc⟩ := hQ
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  let step : α → V → (V → FracCode) → FracCode := fun a R x ↦
    FracCode.sum ((List.range (P.refLists a R).length).map fun i ↦
      FracCode.mul (cQ a (R, i)) (FracCode.prod (((P.refLists a R).getD i []).map x)))
  let t : α → ℕ → V → FracCode := fun a n ↦ Nat.rec (motive := fun _ ↦ V → FracCode)
    (c₀ a) (fun _ ih R ↦ step a R ih) n
  have hts : ∀ a n R, t a (n + 1) R = step a R (t a n) := fun _ _ _ ↦ rfl
  have hval : ∀ a n R,
      ENNReal.ofFracCode (t a n R) = ((G a).generatingMap (Q a))^[n] (x₀ a) R := by
    intro a n
    induction n with
    | zero => exact fun R ↦ (hx₀ a R).symm
    | succ n ih =>
      intro R
      rw [Function.iterate_succ_apply', ← funext ih, P.generatingMap_eq_sum_range hQc, hts]
      simp only [step, ENNReal.ofFracCode_sum, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_prod,
        List.map_map, Function.comp_def]
  have hrows : Computable fun x : α × ℕ × V × List (V × FracCode) ↦ P.refLists x.1 x.2.2.1 :=
    P.computable_rows.comp fst (fst.comp (snd.comp snd))
  have hbody : Computable fun y : (α × ℕ × V × List (V × FracCode)) × ℕ ↦
      FracCode.prod (((P.refLists y.1.1 y.1.2.2.1).getD y.2 []).map fun S ↦
        (y.1.2.2.2.lookup S).getD (FracCode.ofNat 0)) :=
    FracCode.primrec_prod.to_comp.comp
      (list_map ((Primrec.list_getD []).to_comp.comp (hrows.comp fst) snd)
        (option_getD (listLookup.comp snd (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
          (const (FracCode.ofNat 0))).to₂)
  have hg : Computable₂ fun (a : α) (q : ℕ × V × List (V × FracCode)) ↦
      step a q.2.1 fun S ↦ (q.2.2.lookup S).getD (FracCode.ofNat 0) :=
    (FracCode.primrec_sum.to_comp.comp
      (list_map (Primrec.list_range.to_comp.comp (list_length.comp hrows))
        (FracCode.primrec₂_mul.to_comp.comp
          (hcQ.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
          hbody).to₂)).to₂
  have hcomp : Computable₂ fun a (q : ℕ × V) ↦ t a q.1 q.2 :=
    nat_local_rec_graph t (l := fun a R ↦ (P.refLists a R).flatten) (z := c₀)
      (Primrec.list_flatten.to_comp.comp P.computable_rows) hc₀ hg
      (fun _ _ ↦ rfl) fun a n R ↦ by
        rw [hts]
        refine congrArg FracCode.sum (List.map_congr_left fun i hi ↦ ?_)
        refine congrArg (fun l ↦ FracCode.mul (cQ a (R, i)) (FracCode.prod l))
          (List.map_congr_left fun S hS ↦ ?_)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.1 hi),
          Option.getD_some] at hS
        rw [List.lookup_graph _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hS⟩)]
        rfl
  exact ⟨fun a q ↦ t a q.1 q.2, hcomp, hval⟩

/-- **The masses of the derivations of bounded height are a computable family of fractions.** On
a computable presentation, for rows read through fraction codes, the mass of the derivations from
a rule of height at most `k` is named by a fraction code computable jointly in the parameter, `k`
and the rule. For the rows of a law it is the probability that a derivation has height at most
`k`. -/
theorem exists_computable_heightMass (hQ : P.IsComputableRow Q) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧
      ∀ a k R, ENNReal.ofFracCode (c a (k, R)) = (G a).heightMass (Q a) k R := by
  obtain ⟨c, hc, h⟩ := P.exists_computable_iterate_generatingMap hQ (x₀ := fun _ _ ↦ 0)
    (c₀ := fun _ _ ↦ FracCode.ofNat 0) (Computable.const _).to₂
    fun _ _ ↦ (Nat.cast_zero.symm.trans (ENNReal.ofFracCode_ofNat 0).symm)
  exact ⟨c, hc, fun a k R ↦ (h a k R).trans (heightMass_eq_iterate (Q a) k R).symm⟩

/-- The masses of the derivations of bounded height, for rows read through fraction codes on a
computable presentation, are a computable family of points of `[0, ∞]`, uniformly in the
parameter, the height and the rule. -/
theorem isComputable_heightMass (hQ : P.IsComputableRow Q) :
    ENNReal.IsComputable fun q : α × ℕ × V ↦ (G q.1).heightMass (Q q.1) q.2.1 q.2.2 := by
  obtain ⟨c, hc, h⟩ := P.exists_computable_heightMass hQ
  rw [← funext fun q : α × ℕ × V ↦ h q.1 q.2.1 q.2.2]
  exact ENNReal.isComputable_ofFracCode hc

/-! ### The tree total -/

open Computable in
/-- **The tree total is lower semicomputable** on a computable presentation, as a family
in the parameter and the rule, for rows read through fraction codes: it is the supremum over `k`
of the computable fractions that name the masses of the derivations of height at most `k`. For
the rows of a law it is the finishing probability. -/
theorem isLowerSemicomputable_extinctionVector (hQ : P.IsComputableRow Q) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦ (G q.1).extinctionVector (Q q.1) q.2 := by
  obtain ⟨c, hc, h⟩ := P.exists_computable_heightMass hQ
  exact ⟨fun q k ↦ c q.1 (k, q.2), hc.comp (fst.comp fst) (snd.pair (snd.comp fst)), fun q ↦
    (extinctionVector_apply_eq_iSup (Q q.1) q.2).trans (iSup_congr fun k ↦
      ((h q.1 k q.2).trans (heightMass_eq_iterate (Q q.1) k q.2)).symm)⟩

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
