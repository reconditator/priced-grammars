/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.CharP.Defs

/-!
# Masks — the masked productivity test and the unmasked subgraph

A *mask* keeps, at each rule `R`, a subset `A R` of its productions; a *kept set* is a mask that
keeps a production at every rule. This file defines the masked productivity
test (productivity through unmasked productions only) for any mask, the kept sets as a type, the
unmasked subgraph `maskSub` of a kept set with the constant per-rule shares `maskMult = n′_R/n_R`
(`n_R` the production count, `n′_R = maskDeg` the unmasked count), and proves that the masked test
transfers to and from the subgraph's productivity.

## Main definitions

* `Skeleton.IsKeptSet`, `Skeleton.KeptSet` — the predicate "keeps a production at every rule",
  and the kept sets: the families of productions bundled with that predicate.
* `Skeleton.maskDeg`, `Skeleton.maskSub`, `Skeleton.maskMult` — the unmasked
  production count, the unmasked subgraph and its constant shares.
* `Skeleton.IsMaskProductive`, `Skeleton.MaskProductive` —
  "productive using unmasked productions only" (the masked productivity test).

## Main results

* `Skeleton.maskProductive_iff_maskSub_productive` — for a kept set, the grammar is
  mask-productive iff the unmasked subgraph is productive.
* `Skeleton.nonempty_unmasked_of_isMaskProductive` — a mask-productive rule keeps an
  unmasked production.
* `Skeleton.isProductive_of_isMaskProductive` — a rule productive through the unmasked
  productions only is productive.
* `Skeleton.sum_maskMult_le`, `Skeleton.maskMult_pos` — the shares are positive
  and satisfy `Σ_p m_p ≤ n′` at every rule.
* `Skeleton.maskSub_n`, `Skeleton.maskSub_stepProdCharge` — the subgraph's
  production count is `n′`, and its production charges `γ_x(p)` are the ambient ones.

## Modeling decisions

* **Grammars and masks.** A grammar is a `Skeleton` on a finite rule set; a mask is a fixed
  finite set `A R` of productions at each rule. The subgraph `maskSub` keeps the rules, restricts
  the productions at `R` to `A R` and inherits multiplicities and surcharges.
* **The shares.** `maskMult` is the constant `n′_R/n_R` at every production of `R`, read as shares
  on `maskSub`. They are the shares under which a harmonic update keeping the full count `n_R` in
  the numerator and summing over `A R` only in the denominator reads as the operator at shares
  (`PhiAtShares`) on `maskSub`; this file defines the shares and proves their bounds, not that
  identity.
* **Kept sets are a type.** `KeptSet G` is the subtype of the families satisfying `IsKeptSet`,
  read as its family by a coercion; the unmasked subgraph and its shares are defined on it only, so
  the subgraph keeps a production at every rule of `G`. The masked productivity
  test and the unmasked count are defined for every family; mask-productivity implies the kept-set
  property at the rules it reaches (`nonempty_unmasked_of_isMaskProductive`).

## Scope

The mask is fixed; masks that change are not treated. No masked operator, iteration or
convergence statement is in this file: only the masked productivity test, the subgraph, the shares
and their elementary properties. The unmasked subgraph is not defined for a family that empties a
rule.

## Tags

skeleton, mask, harmonic mean, productivity, productivity test
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (A : ∀ R, Finset (G.Production R))

/-- `n′_R` — the number of unmasked productions at `R`. -/
def maskDeg (R : V) : ℕ := (A R).card

/-- **The masked productivity test** — the productive set computed using unmasked productions only,
those in the set `A R` that the mask `A` keeps at the rule `R`: `R` joins when some UNMASKED
production of it has all references already in. -/
inductive IsMaskProductive : V → Prop
  | step {R : V} (p : G.Production R) (hp : p ∈ A R)
      (h : ∀ S, G.mult R p S ≠ 0 → IsMaskProductive S) : IsMaskProductive R

/-- Every rule is productive using unmasked productions only. -/
def MaskProductive : Prop := ∀ R, G.IsMaskProductive A R

/-- A mask-productive rule retains at least one unmasked production. -/
lemma nonempty_unmasked_of_isMaskProductive {R : V}
    (h : G.IsMaskProductive A R) : (A R).Nonempty := by
  cases h with
  | step p hp _ => exact ⟨p, hp⟩

/-! ### Kept sets -/

/-- A **kept set**: a family `A R` of productions that is nonempty at every rule. -/
def IsKeptSet (A : ∀ R, Finset (G.Production R)) : Prop :=
  ∀ R, (A R).Nonempty

/-- **The kept sets of `G`**: the families of productions that keep a production at every rule,
each family bundled with that fact. -/
abbrev KeptSet : Type _ := {A : ∀ R, Finset (G.Production R) // G.IsKeptSet A}

/-- A kept set read as its family of productions. -/
instance : CoeFun G.KeptSet (fun _ => ∀ R, Finset (G.Production R)) := ⟨Subtype.val⟩

variable {G} in
/-- Two kept sets with the same productions at every rule are equal. -/
@[ext]
theorem KeptSet.ext {K L : G.KeptSet} (h : ∀ R, K R = L R) : K = L :=
  Subtype.ext (funext h)

variable {G} in
/-- A kept set keeps a production at every rule. -/
theorem KeptSet.nonempty (K : G.KeptSet) {R : V} : (K R).Nonempty :=
  K.2 R

/-! ### The unmasked subgraph and the share reduction -/

variable (K : G.KeptSet)

/-- The unmasked subgraph of a kept set: same rules, productions restricted to `K R`,
multiplicities and surcharges inherited. -/
def maskSub : Skeleton V where
  Production R := {p : G.Production R // p ∈ K R}
  eFin R := FinsetCoe.fintype (K R)
  nonempty R := let ⟨p, hp⟩ := K.nonempty (R := R); ⟨⟨p, hp⟩⟩
  mult R p S := G.mult R p.1 S
  cost R p := G.cost R p.1
  cost_nonneg R p := G.cost_nonneg R p.1

/-- The subgraph's out-degree is the unmasked count `n′`. -/
lemma maskSub_n (R : V) : (G.maskSub K).n R = G.maskDeg K R := by
  simp only [maskSub, n, maskDeg]
  exact Finset.card_attach

/-- The subgraph's production charges `γ_x(p)` agree with the ambient ones. -/
lemma maskSub_stepProdCharge (x : V → ℝ) {R : V} (p : (G.maskSub K).Production R) :
    (G.maskSub K).stepProdCharge x p = G.stepProdCharge x p.1 := rfl

/-- The reduction's shares: the constant `n′_R/n_R` at each rule. -/
noncomputable def maskMult : ∀ R, (G.maskSub K).Production R → ℝ :=
  fun R _ => (G.maskDeg K R : ℝ) / (G.n R : ℝ)

/-- `n′ ≤ n`. -/
lemma maskDeg_le_n (R : V) : G.maskDeg A R ≤ G.n R := by
  classical
  have h := Finset.card_le_univ (A R)
  simpa [maskDeg, n, Finset.card_univ] using h

/-- The reduction's shares are positive wherever a production exists. -/
lemma maskMult_pos : ∀ R (p : (G.maskSub K).Production R), 0 < G.maskMult K R p := by
  intro R p
  have h1 : 0 < G.maskDeg K R := Finset.card_pos.mpr ⟨p.1, p.2⟩
  have h2 : 0 < G.n R := lt_of_lt_of_le h1 (G.maskDeg_le_n K R)
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-! ### Productivity transfer -/

/-- Mask-productivity implies productivity of the unmasked subgraph. -/
lemma isProductive_maskSub_of_isMaskProductive {R : V}
    (h : G.IsMaskProductive K R) : (G.maskSub K).IsProductive R := by
  induction h with
  | @step R p hp _ ih => exact .step ⟨p, hp⟩ fun S hS => ih S hS

/-- Conversely, subgraph productivity gives mask-productivity: a kept set keeps a production at
every rule. -/
lemma isMaskProductive_of_isProductive_maskSub {R : V}
    (h : (G.maskSub K).IsProductive R) : G.IsMaskProductive K R := by
  induction h with
  | @step R p _ ih => exact .step p.1 p.2 fun S hS => ih S hS

/-- A rule productive through the unmasked productions only is productive. -/
theorem isProductive_of_isMaskProductive (A : ∀ R, Finset (G.Production R)) {R : V}
    (h : G.IsMaskProductive A R) : G.IsProductive R := by
  induction h with
  | @step R p _ _ ih => exact .step p fun S hS => ih S hS

/-- The masked productivity test transfers: mask-productive ⟺ the unmasked subgraph is
productive, for a kept set. -/
theorem maskProductive_iff_maskSub_productive :
    G.MaskProductive K ↔ (G.maskSub K).Productive := by
  constructor
  · intro h R
    exact G.isProductive_maskSub_of_isMaskProductive K (h R)
  · intro h R
    exact G.isMaskProductive_of_isProductive_maskSub K (h R)

/-- The reduction's shares satisfy the divergence-restoring condition
`Σ_p m_p ≤ n′` automatically: `n′·(n′/n) = n′²/n ≤ n′`. -/
lemma sum_maskMult_le (R : V) :
    ∑ p : (G.maskSub K).Production R, G.maskMult K R p ≤ ((G.maskSub K).n R : ℝ) := by
  simp only [maskMult]
  rw [Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card ((G.maskSub K).Production R) = (G.maskSub K).n R from rfl]
  rw [G.maskSub_n K, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (G.maskDeg K R) with h0 | hpos
  · simp [h0]
  · have hn : 0 < G.n R := lt_of_lt_of_le hpos (G.maskDeg_le_n K R)
    have hle : (G.maskDeg K R : ℝ) ≤ (G.n R : ℝ) := by
      exact_mod_cast G.maskDeg_le_n K R
    have hnpos : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast hn
    have hdpos : (0 : ℝ) < (G.maskDeg K R : ℝ) := by exact_mod_cast hpos
    calc (G.maskDeg K R : ℝ) * ((G.maskDeg K R : ℝ) / (G.n R : ℝ))
        ≤ (G.maskDeg K R : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hdpos.le
          rw [div_le_one hnpos]
          exact hle
      _ = (G.maskDeg K R : ℝ) := mul_one _

end Skeleton

open PricedGrammars.Skeleton in
/-- **Mask-productivity is monotone in the mask.** -/
theorem SupportFamily.isMaskProductive_mono {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {A B : (R : V) → Finset (G.Production R)}
    (hAB : ∀ (R : V), A R ⊆ B R) {R : V} (h : G.IsMaskProductive A R) : G.IsMaskProductive B R := by
  induction h with
  | step p hp _ ih => exact .step p (hAB _ hp) ih

/-- **Productivity of masks is monotone**: if the sub-grammar of a kept set `K` is productive, so
is that of every larger kept set. -/
theorem Skeleton.productive_maskSub_mono {V : Type*} [Fintype V]
    (H : PricedGrammars.Skeleton V) {K L : H.KeptSet} (hKL : ∀ (R : V), K R ⊆ L R)
    (h : (H.maskSub K).Productive) : (H.maskSub L).Productive := fun R =>
  H.isProductive_maskSub_of_isMaskProductive L
    (SupportFamily.isMaskProductive_mono hKL
      (((H.maskProductive_iff_maskSub_productive K).2 h) R))

end PricedGrammars
