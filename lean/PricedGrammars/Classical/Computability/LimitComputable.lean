/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Limit-computable predicates

A predicate is limit-computable when some machine, asked again and again, gives a computable
sequence of answers that is right from some stage on; nothing tells which stage that is. Such a
predicate is at both second levels of the arithmetical hierarchy, so a predicate complete at either
of them has no such machine.

## Main definitions

* `ArithmeticalHierarchy.IsLimitComputable p` — a computable `Bool`-valued function of the
  parameter and a stage is, at every parameter, the truth value of `p` from some stage on.

## Main results

* `ComputablePred.isLimitComputable` — a computable predicate is limit-computable.
* `IsLimitComputable.isPi_two`, `IsLimitComputable.isSigma_two` — a limit-computable predicate is
  `Π⁰₂` and `Σ⁰₂`.
* `IsPiComplete.not_isLimitComputable`, `IsSigmaComplete.not_isLimitComputable` — a predicate
  complete at `Π⁰₂` or at `Σ⁰₂` is not limit-computable.

## Modeling decisions

* The stage from which the answers are right depends on the parameter and is not computed.

## Scope

* The converse, that a predicate at both second levels is limit-computable (Shoenfield's limit
  lemma), is not proved here.

## References

* R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 3.

## Tags

limit-computable, arithmetical hierarchy, trial and error
-/

@[expose] public section

namespace ArithmeticalHierarchy

variable {α : Type*} [Primcodable α]

/-- **Limit-computable**: some computable sequence of answers is right from some stage on. -/
def IsLimitComputable (p : α → Prop) : Prop :=
  ∃ g : α → ℕ → Bool, Computable₂ g ∧ ∀ a, ∃ N, ∀ n, N ≤ n → (g a n = true ↔ p a)

/-- A computable predicate is limit-computable: every answer is right. -/
theorem _root_.ComputablePred.isLimitComputable {p : α → Prop} (h : ComputablePred p) :
    IsLimitComputable p := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 h
  exact ⟨fun a _ ↦ g a, (hg.comp Computable.fst).to₂, fun _ ↦ ⟨0, fun _ _ ↦ Iff.rfl⟩⟩

theorem IsLimitComputable.not {p : α → Prop} (h : IsLimitComputable p) :
    IsLimitComputable fun a ↦ ¬ p a := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun a n ↦ !g a n, (Primrec.not.to_comp.comp hg).to₂, fun a ↦ ?_⟩
  obtain ⟨N, hN⟩ := h a
  refine ⟨N, fun n hn ↦ ?_⟩
  have := not_congr (hN n hn)
  simpa using this

/-- **A limit-computable predicate is `Π⁰₂`**: the answer "yes" returns past every stage. -/
theorem IsLimitComputable.isPi_two {p : α → Prop} (h : IsLimitComputable p) : IsPi 2 p := by
  obtain ⟨g, hg, h⟩ := h
  refine isPi_succ_iff.2 ⟨fun a N ↦ ∃ n : ℕ, (decide (N ≤ n) && g a n) = true,
    isSigma_one_iff.2 (rePred_iff_exists_computable₂.2 ⟨fun x n ↦ decide (x.2 ≤ n) && g x.1 n,
      (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)
        (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂, fun _ ↦ Iff.rfl⟩),
    fun a ↦ ?_⟩
  obtain ⟨N, hN⟩ := h a
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun hp M ↦ ⟨max M N, le_max_left _ _, (hN _ (le_max_right _ _)).2 hp⟩, fun hp ↦ ?_⟩
  obtain ⟨n, hn, hgn⟩ := hp N
  exact (hN n hn).1 hgn

/-- **A limit-computable predicate is `Σ⁰₂`.** -/
theorem IsLimitComputable.isSigma_two {p : α → Prop} (h : IsLimitComputable p) : IsSigma 2 p :=
  isPi_not_iff.1 h.not.isPi_two

/-- **A `Π⁰₂`-complete predicate is not limit-computable.** -/
theorem IsPiComplete.not_isLimitComputable {p : α → Prop} (h : IsPiComplete 2 p) :
    ¬ IsLimitComputable p := fun hl ↦ h.not_isSigma hl.isSigma_two

/-- **A `Σ⁰₂`-complete predicate is not limit-computable.** -/
theorem IsSigmaComplete.not_isLimitComputable {p : α → Prop} (h : IsSigmaComplete 2 p) :
    ¬ IsLimitComputable p := fun hl ↦ h.not_isPi hl.isPi_two

end ArithmeticalHierarchy
