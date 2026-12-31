/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Countable.SigmaStart
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Classical.Order.FixedPointSemiconj

/-!
# Grammars side by side: the solved charges are the families of solved charges

The disjoint union `CountableSkeleton.sigma` of a family of countable skeletons prices copy by
copy. This module reads that at every fixed point of the charged operator, not only at the least:
a vector on the union is fixed exactly when its restriction to every copy is fixed by the copy's
charged operator, so the solved charges of the union are exactly the families of solved charges of
the copies, and the greatest fixed point is also computed copy by copy. A fresh start over a
skeleton (`CountableSkeleton.addStart`) adds one rule and nothing else: a solved charge of the
started skeleton is a solved charge of the skeleton together with the start's value, which the
charged operator fixes. The reachability and productivity of the copies carry to the union with a
fresh start.

The same holds for a rule cut whose kept productions never cross a split of the rules: the cut
grammar prices each part of the split on its own, and its solved charges are exactly the families
of solved charges of the parts, each part the system on its rules
(`CountableSkeleton.componentSkeleton`).

## Main results

* `CountableSkeleton.sigma_chargedPhiAtShares_eq_self_iff`,
  `CountableSkeleton.sigma_isSolvedCharge_iff` — a vector on the disjoint union is a fixed point
  (a solved charge) iff its restriction to every copy is one; any charge, any shares.
* `CountableSkeleton.sigma_gfp_apply` — the greatest fixed point of the union is, in every copy,
  the greatest fixed point of the copy; any charge, any shares.
* `CountableSkeleton.addStart_isSolvedCharge_iff` — a solved charge of a fresh start over `G` is a
  solved charge of `G` with a positive finite value at the start that the charged operator fixes.
* `CountableSkeleton.sigmaStart_isPreconditioned`, `CountableSkeleton.sigmaStart_productive` —
  the union with a fresh start reaches every rule from the start when every copy reaches all its
  rules from its own start, and is productive when every copy is.
* `CountableSkeleton.chargedPhiAtShares_keptShares_eq_componentSkeleton`,
  `CountableSkeleton.isSolvedCharge_keptShares_iff_componentSkeleton`,
  `CountableSkeleton.isSolvedCharge_keptShares_glue_iff` — when no kept production references a
  rule of another part of a split `σ : V → ι`, the charged operator at the kept shares is, at every
  rule, that of the system on the rule's part, and the solved charges at the kept shares are
  exactly the families of solved charges of the parts; any charge, any shares.

## Modeling decisions

* **Side by side is the disjoint union.** Two grammars side by side are the family union
  `CountableSkeleton.sigma` over a two-element index; the statements are given for any family.
* **The part of a split** is the system on the rules `{R | σ R = j}`
  (`CountableSkeleton.componentSkeleton`): the rules of the part with all their productions, every
  reference leaving the part dropped. The cut productions keep share zero there, so they contribute
  nothing to the charged operator, as in the cut grammar. The kept sets are asked only to stay
  inside the parts; the cut of exactly the crossing productions is one instance.
* **A family of vectors on the parts** is glued into one vector on `V` by reading the part of each
  rule: `R ↦ y (σ R) ⟨R, rfl⟩`.

## Scope

Only fixed points and solved charges are compared; the pricing output, the laws and the
derivations of the union are not restated here. The fresh start is the one of
`CountableSkeleton.addStart` (one production per target, each referencing its target once); a
start with a production referencing several copies at once is not treated. For the rule cut, the
correspondence between solved charges of the grammar and of the cut grammar is not restated here;
this module adds only the reading of the cut grammar's solved charges part by part.

## Tags

countable skeleton, disjoint union, side by side, fresh start, solved charge, greatest fixed point,
rule cut, split
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u w

section Sigma

variable {ι : Type*} {V : ι → Type*} {G : ∀ j, CountableSkeleton (V j)}

/-- **The fixed points of the union are the families of fixed points of the copies**: a vector on
the disjoint union is fixed by the charged operator iff its restriction to every copy is fixed by
the copy's charged operator; any charge, any shares. -/
theorem sigma_chargedPhiAtShares_eq_self_iff (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (m : ∀ R, (sigma G).Production R → ℝ≥0∞) (x : (Σ j, V j) → ℝ≥0∞) :
    (sigma G).chargedPhiAtShares γ m x = x ↔
      ∀ j, (G j).chargedPhiAtShares (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩)
        (fun S => x ⟨j, S⟩) = fun S => x ⟨j, S⟩ := by
  simp only [funext_iff, Sigma.forall, sigma_chargedPhiAtShares_apply]

/-- **The solved charges of the union are the families of solved charges of the copies**: a
vector on the disjoint union is a solved charge iff its restriction to every copy is a solved
charge of the copy; any charge, any shares. -/
theorem sigma_isSolvedCharge_iff (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (m : ∀ R, (sigma G).Production R → ℝ≥0∞) (x : (Σ j, V j) → ℝ≥0∞) :
    (sigma G).IsSolvedCharge γ m x ↔
      ∀ j, (G j).IsSolvedCharge (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩) (fun S => x ⟨j, S⟩) := by
  constructor
  · intro h j
    exact ⟨fun S => h.pos _, fun S => h.ne_top _,
      (sigma_chargedPhiAtShares_eq_self_iff γ m x).mp h.fixed j⟩
  · intro h
    exact ⟨fun R => (h R.1).pos R.2, fun R => (h R.1).ne_top R.2,
      (sigma_chargedPhiAtShares_eq_self_iff γ m x).mpr fun j => (h j).fixed⟩

/-- **The greatest fixed point of the union is computed copy by copy**: at `⟨j, R⟩` it is the
greatest fixed point of the copy `G j` at the restricted charge and shares. -/
theorem sigma_gfp_apply (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (m : ∀ R, (sigma G).Production R → ℝ≥0∞) (j : ι) (R : V j) :
    OrderHom.gfp ((sigma G).chargedPhiAtShares γ m) ⟨j, R⟩ =
      OrderHom.gfp ((G j).chargedPhiAtShares (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩)) R :=
  (congrFun (OrderHom.gfp_eq_comp_of_semiconj (Sigma.mk j)
    (f := (G j).chargedPhiAtShares (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩))
    (g := (sigma G).chargedPhiAtShares γ m)
    fun s => funext fun S => (sigma_chargedPhiAtShares_apply γ m s j S).symm) R).symm

/-- A reference inside a copy is a reference of the union. -/
theorem sigma_refs_mk {j : ι} {R S : V j} (h : (G j).Refs R S) :
    (sigma G).Refs ⟨j, R⟩ ⟨j, S⟩ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rwa [sigma_mult_apply_mk]⟩

/-- Reachability inside a copy is reachability in the union. -/
theorem sigma_reach_mk {j : ι} {R S : V j} (h : (G j).Reach R S) :
    (sigma G).Reach ⟨j, R⟩ ⟨j, S⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (sigma_refs_mk hab)

/-- A productive rule of a copy is productive in the union. -/
theorem sigma_isProductive_mk {j : ι} {R : V j} (h : (G j).IsProductive R) :
    (sigma G).IsProductive ⟨j, R⟩ := by
  induction h with
  | step p _ ih =>
    refine IsProductive.step (G := sigma G) (R := ⟨j, _⟩) p fun S hS => ?_
    obtain ⟨i, S⟩ := S
    by_cases hij : i = j
    · subst hij
      exact ih S (by rwa [sigma_mult_apply_mk] at hS)
    · exact absurd (sigma_mult_apply_of_ne hij p S) hS

end Sigma

section AddStart

variable {V : Type u} {G : CountableSkeleton.{u, w} V} {ι : Type w} [Countable ι] [Nonempty ι]
  (target : ι → V)

/-- **A solved charge of a fresh start over `G`** is a solved charge of `G` (read on the old
rules) with a positive finite value at the start, fixed there by the charged operator: the
share-weighted harmonic mean of `γ°_i + x(target i)`. -/
theorem addStart_isSolvedCharge_iff (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) (x : Option V → ℝ≥0∞) :
    (G.addStart target).IsSolvedCharge γ m x ↔
      G.IsSolvedCharge (fun S => γ (some S)) (fun S => m (some S)) (fun S => x (some S)) ∧
        0 < x none ∧ x none ≠ ⊤ ∧
          (∑' i : ι, m none i / (γ none i + x (some (target i))))⁻¹ = x none := by
  constructor
  · intro h
    refine ⟨⟨fun S => h.pos _, fun S => h.ne_top _, funext fun S => ?_⟩, h.pos none,
      h.ne_top none, ?_⟩
    · rw [← addStart_chargedPhiAtShares_some]
      exact congrFun h.fixed (some S)
    · rw [← addStart_chargedPhiAtShares_none]
      exact congrFun h.fixed none
  · rintro ⟨h, h0, ht, hnone⟩
    refine ⟨fun R => ?_, fun R => ?_, funext fun R => ?_⟩
    · cases R with
      | none => exact h0
      | some S => exact h.pos S
    · cases R with
      | none => exact ht
      | some S => exact h.ne_top S
    · cases R with
      | none => rw [addStart_chargedPhiAtShares_none, hnone]
      | some S => rw [addStart_chargedPhiAtShares_some]; exact congrFun h.fixed S

/-- An old reference is a reference of the fresh start. -/
theorem addStart_refs_some {R S : V} (h : G.Refs R S) :
    (G.addStart target).Refs (some R) (some S) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rwa [addStart_mult_some_some]⟩

/-- **The fresh start reaches every rule its targets reach.** -/
theorem addStart_reach_none_some {i : ι} {R : V} (h : G.Reach (target i) R) :
    (G.addStart target).Reach none (some R) := by
  have h0 : (G.addStart target).Refs none (some (target i)) :=
    ⟨i, by rw [addStart_mult_none, if_pos rfl]; exact one_ne_zero⟩
  induction h with
  | refl => exact Relation.ReflTransGen.single h0
  | tail _ hab ih => exact ih.tail (addStart_refs_some target hab)

/-- A productive old rule is productive in the fresh start. -/
theorem addStart_isProductive_some {R : V} (h : G.IsProductive R) :
    (G.addStart target).IsProductive (some R) := by
  induction h with
  | step p _ ih =>
    refine IsProductive.step (G := G.addStart target) (R := some _) p fun S hS => ?_
    cases S with
    | none => exact absurd (addStart_mult_some_none target _ p) hS
    | some S => exact ih S (by rwa [addStart_mult_some_some] at hS)

/-- **The fresh start over a productive skeleton is productive.** -/
theorem addStart_productive (h : G.Productive) : (G.addStart target).Productive := by
  intro R
  cases R with
  | some R => exact addStart_isProductive_some target (h R)
  | none =>
    let i : ι := Classical.arbitrary ι
    refine IsProductive.step (G := G.addStart target) (R := none) i fun S hS => ?_
    rw [addStart_mult_none] at hS
    split_ifs at hS with hS'
    · rw [← hS']
      exact addStart_isProductive_some target (h _)
    · exact absurd rfl hS

end AddStart

section SigmaStart

variable {ι : Type w} [Countable ι] [Nonempty ι] {V : ι → Type u}
  {G : ∀ j, CountableSkeleton.{u, w} (V j)} {s : ∀ j, V j}

/-- **The union with a fresh start reaches every rule from the start** when every copy reaches
all its rules from its own start. -/
theorem sigmaStart_isPreconditioned (h : ∀ j, (G j).IsPreconditioned (s j)) :
    (sigmaStart G s).IsPreconditioned none := by
  intro R
  cases R with
  | none => exact Relation.ReflTransGen.refl
  | some R =>
    exact addStart_reach_none_some (G := sigma G) (fun j => ⟨j, s j⟩) (sigma_reach_mk (h R.1 R.2))

/-- **The union with a fresh start of productive skeletons is productive.** -/
theorem sigmaStart_productive (h : ∀ j, (G j).Productive) : (sigmaStart G s).Productive :=
  addStart_productive (G := sigma G) _ fun R => sigma_isProductive_mk (h R.1 R.2)

end SigmaStart

section Split

variable {V : Type*} {G : CountableSkeleton V} {ι : Type*}

/-- **The cut grammar prices each part of a split on its own**: when no kept production references
a rule of another part of `σ`, the charged operator at the kept shares is, at every rule `R`, that
of the system on the part of `R` at the restricted charge, kept shares and vector; any charge, any
shares, any vector. -/
theorem chargedPhiAtShares_keptShares_eq_componentSkeleton (σ : V → ι)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ∀ R, Set (G.Production R)}
    (hA : ∀ R, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → σ S = σ R) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ (G.keptShares m A) x R =
      (G.componentSkeleton {S | σ S = σ R}).chargedPhiAtShares (fun S => γ S.1)
        (fun S => G.keptShares m A S.1) (fun S => x S.1) ⟨R, (rfl : σ R = σ R)⟩ := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun p => ?_)
  by_cases hp : p ∈ A R
  · congr 1
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
    congr 1
    refine (tsum_congr fun S => ?_).trans
      ((tsum_subtype {S | σ S = σ R} (fun S => (G.mult R p S : ℝ≥0∞) * x S)).symm.trans rfl)
    by_cases hS : σ S = σ R
    · simp [Set.indicator, hS]
    · have h0 : G.mult R p S = 0 := by
        by_contra h0
        exact hS (hA R p hp S h0)
      simp [Set.indicator, hS, h0]
  · simp [keptShares_apply, Set.indicator_of_notMem hp]

/-- **The solved charges of the cut grammar are the families of solved charges of the parts**:
when no kept production references a rule of another part of `σ`, a vector is a solved charge at
the kept shares iff its restriction to every part is a solved charge of the system on that part. -/
theorem isSolvedCharge_keptShares_iff_componentSkeleton (σ : V → ι)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ∀ R, Set (G.Production R)}
    (hA : ∀ R, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → σ S = σ R) (x : V → ℝ≥0∞) :
    G.IsSolvedCharge γ (G.keptShares m A) x ↔
      ∀ j, (G.componentSkeleton {S | σ S = j}).IsSolvedCharge (fun S => γ S.1)
        (fun S => G.keptShares m A S.1) (fun S => x S.1) := by
  constructor
  · intro h j
    refine ⟨fun S => h.pos _, fun S => h.ne_top _, funext fun S => ?_⟩
    obtain ⟨S, hS⟩ := S
    change σ S = j at hS
    subst hS
    rw [← chargedPhiAtShares_keptShares_eq_componentSkeleton σ γ m hA x S]
    exact congrFun h.fixed S
  · intro h
    refine ⟨fun R => (h (σ R)).pos ⟨R, rfl⟩, fun R => (h (σ R)).ne_top ⟨R, rfl⟩,
      funext fun R => ?_⟩
    rw [chargedPhiAtShares_keptShares_eq_componentSkeleton σ γ m hA x R]
    exact congrFun (h (σ R)).fixed ⟨R, rfl⟩

/-- **Every family of solved charges of the parts glues to a solved charge of the cut grammar,
and only such families**: when no kept production references a rule of another part of `σ`, the
vector reading `y j` on the part `j` is a solved charge at the kept shares iff every `y j` is a
solved charge of the system on the part `j`. -/
theorem isSolvedCharge_keptShares_glue_iff (σ : V → ι)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ∀ R, Set (G.Production R)}
    (hA : ∀ R, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → σ S = σ R)
    (y : ∀ j, ({S | σ S = j} : Set V) → ℝ≥0∞) :
    G.IsSolvedCharge γ (G.keptShares m A) (fun R => y (σ R) ⟨R, rfl⟩) ↔
      ∀ j, (G.componentSkeleton {S | σ S = j}).IsSolvedCharge (fun S => γ S.1)
        (fun S => G.keptShares m A S.1) (y j) := by
  rw [isSolvedCharge_keptShares_iff_componentSkeleton σ γ m hA]
  refine forall_congr' fun j => ?_
  have hy : (fun S : ({S | σ S = j} : Set V) => y (σ S.1) ⟨S.1, rfl⟩) = y j := by
    funext S
    obtain ⟨S, hS⟩ := S
    change σ S = j at hS
    subst hS
    rfl
  rw [hy]

end Split

end CountableSkeleton

end PricedGrammars
