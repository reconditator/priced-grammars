/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.OneCounterPattern

/-!
# Codes of linear one-counter patterns with rational laws

A code of a linear one-counter pattern with `m` rules per level lists, for each boundary level and
each index, and once for the interior, the productions of the rule: each with a natural weight and
at most one reference. The law gives a production its weight over the total weight of its rule.
Every code names a pattern and a law, and the type of codes is a coded type, so that a property of
the pattern and its law can be asked to be a computable predicate of the code.

## Main definitions

* `LinearRowCode` — a nonempty list of productions: a weight and at most one reference each, the
  first weight being raised by one.
* `LinearOneCounterCode` — the rows of the boundary levels, at least one level, and of the interior.
* `LinearOneCounterCode.pattern`, `LinearOneCounterCode.law` — the one-counter pattern and the law a
  code names.
* `LinearOneCounterCode.entries` — the productions of a rule with their weights and references, the
  references at absolute levels.

## Main results

* `LinearOneCounterCode.refsBoundedBy_one`, `LinearOneCounterCode.isLawHomogeneous_law` — the
  pattern of a code has at most one reference per production, and its law is the same at every
  interior level.
* `LinearOneCounterCode.exists_productionEquiv` — the productions of a rule are the positions of its
  list of entries, with the reference and the weight the entry gives.

## Modeling decisions

* **Every code is valid.** The list of a row is nonempty by its type and its first weight is read
  raised by one, so the total weight of a row is positive; other weights may be zero.
* **References are natural numbers.** A boundary reference is an absolute level. An interior
  reference `(k, ψ)` is the shift `k - n_∂`, so that no shift falls below `-n_∂`.
* The number `m` of rules per level is a parameter of the type of codes, not part of the code.

## Scope

* At most one reference per production; laws with natural weights, that is, rational laws.
* No statement here says which patterns with which laws have a code.

## Tags

one-counter pattern, probabilistic one-counter automaton, code, rational law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

open CountableSkeleton

/-- A **row of a linear one-counter code** with `m` indices: a nonempty list of productions, each a
natural weight and at most one reference `(k, ψ)`; the first weight `w` is read as `w + 1`. -/
abbrev LinearRowCode (m : ℕ) : Type :=
  (ℕ × Option (ℕ × Fin m)) × List (ℕ × Option (ℕ × Fin m))

namespace LinearRowCode

variable {m : ℕ}

/-- The productions of a row with their weights, the first weight raised by one. -/
def toList (r : LinearRowCode m) : List (ℕ × Option (ℕ × Fin m)) :=
  (r.1.1 + 1, r.1.2) :: r.2

/-- The total weight of a row. -/
def total (r : LinearRowCode m) : ℕ := (r.toList.map Prod.fst).sum

theorem total_pos (r : LinearRowCode m) : 0 < r.total := by
  simp [total, toList]

/-- **The law of a row**: a production has its weight over the total weight. -/
def law (r : LinearRowCode m) : PMF (Fin r.toList.length) :=
  PMF.ofFintype (fun i => ((r.toList.get i).1 : ℝ≥0∞) / r.total) (by
    have h : (∑ i : Fin r.toList.length, ((r.toList.get i).1 : ℝ≥0∞)) = r.total := by
      rw [total, ← Fin.sum_univ_fun_getElem r.toList Prod.fst, Nat.cast_sum]
      rfl
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [h, ENNReal.mul_inv_cancel (by exact_mod_cast r.total_pos.ne') (ENNReal.natCast_ne_top _)])

theorem law_apply (r : LinearRowCode m) (i : Fin r.toList.length) :
    r.law i = ((r.toList.get i).1 : ℝ≥0∞) / r.total := rfl

end LinearRowCode

/-- A **code of a linear one-counter pattern and its law**, `m` rules per level: the rows of the
boundary levels, one row for each index and at least one level, and the rows of the interior. -/
abbrev LinearOneCounterCode (m : ℕ) : Type :=
  ((Fin m → LinearRowCode m) × List (Fin m → LinearRowCode m)) × (Fin m → LinearRowCode m)

namespace LinearOneCounterCode

variable {m : ℕ} (c : LinearOneCounterCode m)

/-- The number `n_∂` of boundary levels of a code. -/
def nBd : ℕ := c.1.2.length + 1

/-- The row of the boundary rule `(n, φ)`, read for `n < n_∂` only; at `n ≥ n_∂` it is the row of
level `0`. -/
def boundaryRow (n : ℕ) (φ : Fin m) : LinearRowCode m := (c.1.1 :: c.1.2).getD n c.1.1 φ

/-- The row of the interior at the index `φ`. -/
def interiorCode (φ : Fin m) : LinearRowCode m := c.2 φ

/-- **The one-counter pattern of a code.** -/
def pattern : OneCounterPattern.{0} (Fin m) where
  nBd := c.nBd
  one_le_nBd := Nat.le_add_left 1 _
  BoundaryProduction n φ := Fin (c.boundaryRow n φ).toList.length
  InteriorProduction φ := Fin (c.interiorCode φ).toList.length
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := ⟨⟨0, Nat.succ_pos _⟩⟩
  interiorFintype _ := inferInstance
  interiorNonempty _ := ⟨⟨0, Nat.succ_pos _⟩⟩
  boundaryMult n φ i := ((c.boundaryRow n φ).toList.get i).2.elim 0 fun S => Finsupp.single S 1
  interiorMult φ i := ((c.interiorCode φ).toList.get i).2.elim 0 fun S =>
    Finsupp.single ((S.1 : ℤ) - c.nBd, S.2) 1
  neg_nBd_le_shift φ i y hy := by
    rcases h : ((c.interiorCode φ).toList.get i).2 with _ | S
    · rw [h] at hy
      exact absurd rfl hy
    · rw [h, Option.elim_some, Finsupp.single_apply_ne_zero] at hy
      rw [hy.1]
      simp

@[simp]
theorem pattern_nBd : c.pattern.nBd = c.nBd := rfl

/-- **The law of a code**: at every rule the law of its row. -/
def law : (oneCounter c.pattern).ProperLaw where
  productionLaw R := if h : R.1 < c.pattern.nBd then
      (c.boundaryRow R.1 R.2).law.map (c.pattern.boundaryEquiv h R.2)
    else (c.interiorCode R.2).law.map (c.pattern.interiorEquiv (not_lt.1 h) R.2)

/-- **The productions of a rule with their weights and references**, the references of an interior
rule `(n, φ)` at the levels `n + k - n_∂`. -/
def entries (R : ℕ × Fin m) : List (ℕ × Option (ℕ × Fin m)) :=
  if R.1 < c.nBd then (c.boundaryRow R.1 R.2).toList
  else (c.interiorCode R.2).toList.map fun e =>
    (e.1, e.2.map fun S => (R.1 - c.nBd + S.1, S.2))

theorem entries_of_le {n : ℕ} (hn : c.nBd ≤ n) (φ : Fin m) :
    c.entries (n, φ) = (c.interiorCode φ).toList.map fun e =>
      (e.1, e.2.map fun S => (n - c.nBd + S.1, S.2)) :=
  if_neg (not_lt.2 hn)

/-- The image of a law under a bijection. -/
theorem map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (a : α) : p.map e (e a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a fun b hb => if_neg fun h => hb (e.injective h).symm,
    if_pos rfl]

theorem law_rows_boundary {n : ℕ} (hn : n < c.pattern.nBd) (φ : Fin m)
    (i : Fin (c.boundaryRow n φ).toList.length) :
    c.law.rows (n, φ) (c.pattern.boundaryEquiv hn φ i) = (c.boundaryRow n φ).law i := by
  change (if h : n < c.pattern.nBd then _ else _ : PMF _) _ = _
  rw [dif_pos hn]
  exact map_equiv_apply _ (c.pattern.boundaryEquiv hn φ) i

theorem law_rows_interior {n : ℕ} (hn : c.pattern.nBd ≤ n) (φ : Fin m)
    (i : Fin (c.interiorCode φ).toList.length) :
    c.law.rows (n, φ) (c.pattern.interiorProd hn i) = (c.interiorCode φ).law i := by
  change (if h : n < c.pattern.nBd then _ else _ : PMF _) _ = _
  rw [dif_neg (not_lt.2 hn)]
  exact map_equiv_apply _ (c.pattern.interiorEquiv hn φ) i

/-- The law of a code is the same at every interior level. -/
theorem isLawHomogeneous_law : c.pattern.IsLawHomogeneous c.law := fun _ hn φ i =>
  (c.law_rows_interior hn φ i).trans (c.law_rows_interior le_rfl φ i).symm

/-- The interior row of the law of a code is the law of the interior row. -/
theorem interiorRow_law (φ : Fin m) (i : Fin (c.interiorCode φ).toList.length) :
    c.pattern.interiorRow c.law.rows φ i = (c.interiorCode φ).law i :=
  c.law_rows_interior le_rfl φ i

/-- **The productions of a rule are the positions of its list of entries**: a production has the
references of its entry, at most one, and as probability the weight of its entry over the total
weight of the list, which is positive. -/
theorem exists_productionEquiv (R : ℕ × Fin m) :
    ∃ (e : (oneCounter c.pattern).Production R ≃ Fin (c.entries R).length) (t : ℕ), 0 < t ∧
      t = ((c.entries R).map Prod.fst).sum ∧ ∀ p, (oneCounter c.pattern).mult R p =
          ((c.entries R).get (e p)).2.elim 0 (fun S => Finsupp.single S 1) ∧
        c.law.rows R p = (((c.entries R).get (e p)).1 : ℝ≥0∞) / t := by
  obtain ⟨n, φ⟩ := R
  by_cases hn : n < c.pattern.nBd
  · have hE : c.entries (n, φ) = (c.boundaryRow n φ).toList := if_pos hn
    rw [hE]
    refine ⟨(c.pattern.boundaryEquiv hn φ).symm, _, (c.boundaryRow n φ).total_pos, rfl, fun p => ?_⟩
    obtain ⟨i, rfl⟩ := (c.pattern.boundaryEquiv hn φ).surjective p
    have hi := (c.pattern.boundaryEquiv hn φ).symm_apply_apply i
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun j : Fin (c.boundaryRow n φ).toList.length =>
        (((c.boundaryRow n φ).toList.get j).2.elim 0 fun S => Finsupp.single S 1 :
          (ℕ × Fin m) →₀ ℕ)) hi).symm
    · exact (c.law_rows_boundary hn φ i).trans
        (congrArg (fun j : Fin (c.boundaryRow n φ).toList.length =>
          (c.boundaryRow n φ).law j) hi).symm
  · have hn' := not_lt.1 hn
    have hE := c.entries_of_le hn' φ
    have hlen : (c.interiorCode φ).toList.length = (c.entries (n, φ)).length := by
      rw [hE, List.length_map]
    refine ⟨(c.pattern.interiorEquiv hn' φ).symm.trans (finCongr hlen), _,
      (c.interiorCode φ).total_pos, by
        rw [hE, List.map_map]; rfl, fun p => ?_⟩
    obtain ⟨i, rfl⟩ := (c.pattern.interiorEquiv hn' φ).surjective p
    have hi : (((c.pattern.interiorEquiv hn' φ).symm.trans (finCongr hlen))
        (c.pattern.interiorEquiv hn' φ i) : ℕ) =
        Fin.val (n := (c.interiorCode φ).toList.length) i := rfl
    have hget : (c.entries (n, φ)).get (((c.pattern.interiorEquiv hn' φ).symm.trans
        (finCongr hlen)) (c.pattern.interiorEquiv hn' φ i)) =
        (((c.interiorCode φ).toList.get i).1,
          ((c.interiorCode φ).toList.get i).2.map fun S => (n - c.nBd + S.1, S.2)) := by
      simp only [List.get_eq_getElem, hi, hE, List.getElem_map]
      rfl
    rw [hget]
    refine ⟨?_, c.law_rows_interior hn' φ i⟩
    ext ⟨k, ψ⟩
    have hk : (oneCounter c.pattern).mult (n, φ) (c.pattern.interiorEquiv hn' φ i) (k, ψ) =
        (((c.interiorCode φ).toList.get i).2.elim 0 fun S =>
          Finsupp.single ((S.1 : ℤ) - c.nBd, S.2) 1 : (ℤ × Fin m) →₀ ℕ) ((k : ℤ) - n, ψ) := rfl
    rw [hk]
    have hn2 : c.nBd ≤ n := hn'
    rcases ((c.interiorCode φ).toList.get i).2 with _ | S
    · rfl
    · simp only [Option.elim_some, Option.map_some, Finsupp.single_apply, Prod.mk.injEq]
      refine if_congr ?_ rfl rfl
      omega

/-- The pattern of a code has at most one reference per production. -/
theorem refsBoundedBy_one : (oneCounter c.pattern).RefsBoundedBy 1 := fun R p => by
  obtain ⟨e, t, -, -, h⟩ := c.exists_productionEquiv R
  rw [refCount, (h p).1]
  rcases ((c.entries R).get (e p)).2 with _ | S <;> simp

end LinearOneCounterCode

end PricedGrammars

end
