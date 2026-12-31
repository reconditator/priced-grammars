/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CutTableDerivations
public import PricedGrammars.Countable.InliningTransitivity
public import PricedGrammars.Countable.KeptLabeledCopy
public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.SkeletonRuleIso
import PricedGrammars.Classical.Data.FinsuppSigmaFiber
import PricedGrammars.Countable.ExactDepthLimit
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.SkeletonRuleIsoLivePart
import PricedGrammars.Countable.SkeletonRuleIsoPricing

/-!
# The one-counter pattern as the kept part of the labelled copy at the levels

A one-counter pattern `O` with indices `Φ` has a *base grammar* on the indices: at index `φ` the
boundary productions of every boundary level `m < n_∂` and the interior list of `φ`, each with
the levels of its references forgotten. On the rooted labelled copy of the base grammar by the
levels `ℕ`, the *kept set* keeps at the copy `⟨φ, n⟩` the boundary list of level `n` below `n_∂`
and the interior list at `n ≥ n_∂`, each production with the *shift labels* at level `n`: the
absolute level of each reference of a boundary production, `n + j` at a reference of shift `j` of
an interior production (never below `0`, as every interior shift is at least `−n_∂`). The masked
synchronised skeleton of this kept set is the pattern: the copy `⟨φ, n⟩` is the rule `(n, φ)`.
Derivations of the pattern are derivations of the base grammar with a (unique) run; the named law
of the kept table of a law of the pattern is its conditioned law; and the derivations of the
pattern that stay at interior levels are exactly those that forget into the one-rule projection.

## Main definitions

* `OneCounterPattern.baseSkeleton` — the base grammar.
* `OneCounterPattern.levelRefEquiv`, `OneCounterPattern.refLevel` — a matching of the references
  of a reference multiset with its levels forgotten to the references of the multiset, and the level
  it names at each reference.
* `OneCounterPattern.levelTuple`, `OneCounterPattern.IsLevelOf`, `OneCounterPattern.keptSet` —
  the shift labels at a level, the productions of a level, and the kept set.
* `OneCounterPattern.levelCopy`, `OneCounterPattern.keptCopyIso` — the masked synchronised
  skeleton, and its isomorphism with the pattern.
* `OneCounterPattern.levelRow`, `OneCounterPattern.levelTable` — a row function of the pattern
  read on the copy, and its kept table.
* `OneCounterPattern.projectionToBase`, `OneCounterPattern.interiorCopies` — derivations of the
  one-rule projection read in the base grammar, and the interior copies.

## Main results

* `OneCounterPattern.oneCounter_isSynchronised` — every one-counter pattern (any number of rules per
  level, any boundary) is isomorphic to the masked synchronised skeleton of its base grammar by the
  levels.
* `OneCounterPattern.oneCounter_isSynchronisedGrammar_narrowPart` — the same isomorphism, and at
  every productive start `(n, φ)` the synchronised grammar (the narrowed part of the masked
  skeleton from `⟨φ, n⟩` at the unit table) is isomorphic to the part of the pattern reachable and
  productive from `(n, φ)` (its narrowed part at the unit table); at any start copy with nonzero
  tree totals at the unit table, `OneCounterPattern.nonempty_iso_synchronisedGrammar`;
  `OneCounterPattern.nonempty_iso_synchronisedGrammar_of_productive` — a productive pattern every
  rule of which is reached from `(n, φ)` is the synchronised grammar at `⟨φ, n⟩`.
* `OneCounterPattern.oneCounter_runs` — the derivations of the pattern from `(n, φ)` correspond
  one to one to the pairs (derivation of the base grammar from `φ`, run from level `n`), keeping
  the node count; runs are unique; the run-mass size bound holds from every copy for every table
  on the base grammar.
* `OneCounterPattern.levelTable_namedLaw` — for every law `Q` of the pattern: the tree totals of
  the kept table are the finishing probabilities `q` of `Q`, its named-law rows are the conditioned
  rows `Q(p)·Π q/q`, they vanish off the kept set, and they are the rows of `Q` at every kept
  production iff `Q` finishes.
* `OneCounterPattern.oneRuleProjection_forgottenImage` — a derivation of the masked synchronised
  skeleton forgets into the one-rule projection iff it stays at interior levels; forgetting is
  injective from every copy; every derivation of the one-rule projection is so obtained from a
  high enough level.

## Modeling decisions

* **The base grammar keeps the boundary productions** of every level, tagged by their level; the
  interior list appears once per index. Reference multisets forget the levels (`Finsupp.mapDomain
  Prod.snd`).
* **References.** A reference multiset with its levels forgotten counts references by index only;
  the shift labels need a level at each reference, so the references of each index are matched once
  and for all with the leveled ones of that index (`levelRefEquiv`, a choice); the statements are
  made for the chosen matching.
* **Levels are values.** The labelled copy takes the value set `ℕ` at every index; the kept set is
  read top-down from the parent's level, and it is deterministic, so a run is unique.
* **The start index `s` of the rooted copy** enters only through the root; every statement is made
  at the copies and holds for every `s` and every start weight.
* **Laws.** The kept table of a law `Q` is `Q` read on the kept productions and `0` elsewhere; its
  named law is a reading of that table, never formed from rows.

## Scope

* The restriction to the productive part from a start copy is the narrowed part at the unit table
  (`CountableSkeleton.narrowPart`), which is the live part of the productive unit table
  (`CountableSkeleton.livePart`, `CountableSkeleton.productiveTable`); it is stated at a
  productive start. At an unproductive start (a refused synchronised grammar) nothing is stated,
  and the refusal criterion is not stated here.
* The run-mass size bound is the one-sided bound; finiteness of the size-weighted total of the
  table on the base grammar is a hypothesis of its use.
* The named law of the kept table is the law of the pattern only where the law finishes; on the
  boundary walk at the rows `1/3` it is not
  (`OneCounterPattern.OneCounterKeptCopyWitness.exists_namedLaw_ne_thirdPattern`).

## Tags

one-counter pattern, labelled copy, synchronised grammar, kept set, shift labels, run,
conditioned law, one-rule projection
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton CountableSkeleton.LabeledCopy

universe u v

/-! ### References after the levels are forgotten -/

section References

variable {L Ψ : Type*}

open Classical in
/-- The references of `β.mapDomain Prod.snd` at index `ψ` against those of `β` at index `ψ`. -/
def levelFiberEquiv (β : (L × Ψ) →₀ ℕ) (ψ : Ψ) :
    {z : Σ ψ : (β.mapDomain Prod.snd).support, Fin (β.mapDomain Prod.snd ψ) // z.1.1 = ψ} ≃
      {w : Σ y : β.support, Fin (β y) // w.1.1.2 = ψ} :=
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := Finsupp.card_sigma_filter_eq_mapDomain (β.mapDomain Prod.snd) id ψ
    rw [Finsupp.mapDomain_id] at h1
    exact h1.trans (Finsupp.card_sigma_filter_eq_mapDomain β Prod.snd ψ).symm

/-- **Matching references when the levels are forgotten**: the references of `β.mapDomain
Prod.snd` (grouped by the second coordinate) matched with those of `β`, index by index. -/
def levelRefEquiv (β : (L × Ψ) →₀ ℕ) :
    (Σ ψ : (β.mapDomain Prod.snd).support, Fin (β.mapDomain Prod.snd ψ)) ≃
      Σ y : β.support, Fin (β y) :=
  Equiv.ofFiberEquiv (levelFiberEquiv β)

theorem levelRefEquiv_snd (β : (L × Ψ) →₀ ℕ)
    (z : Σ ψ : (β.mapDomain Prod.snd).support, Fin (β.mapDomain Prod.snd ψ)) :
    (levelRefEquiv β z).1.1.2 = z.1.1 :=
  Equiv.ofFiberEquiv_map (levelFiberEquiv β) z

/-- The level `h(ℓ)` named at a reference of `β.mapDomain Prod.snd` by the level `ℓ` of its
matched reference of `β`. -/
def refLevel (β : (L × Ψ) →₀ ℕ) (h : L → ℕ)
    (z : Σ ψ : (β.mapDomain Prod.snd).support, Fin (β.mapDomain Prod.snd ψ)) : ℕ :=
  h (levelRefEquiv β z).1.1.1

/-- **The references at index `ψ` labelled with level `m`** are as many as those of `β` that `h`
sends to level `m` at index `ψ`. -/
theorem card_filter_refLevel [DecidableEq Ψ] (β : (L × Ψ) →₀ ℕ) (h : L → ℕ) (ψ : Ψ) (m : ℕ) :
    (Finset.univ.filter fun z => z.1.1 = ψ ∧ refLevel β h z = m).card =
      β.mapDomain (fun y => (h y.1, y.2)) (m, ψ) := by
  rw [← Finsupp.card_sigma_filter_eq_mapDomain β (fun y => (h y.1, y.2)) (m, ψ)]
  refine Finset.card_equiv (levelRefEquiv β) fun z => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, refLevel, Prod.mk.injEq,
    levelRefEquiv_snd, and_comm]

end References

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-! ### The base grammar, the shift labels and the kept set -/

/-- **The base grammar** of a one-counter pattern: one rule per index, whose productions are the
boundary productions of every boundary level `m < n_∂` and the interior list of the index, each
with its references read without their levels. -/
def baseSkeleton : CountableSkeleton Φ where
  Production φ := (Σ m : Fin O.nBd, O.BoundaryProduction m φ) ⊕ O.InteriorProduction φ
  countable _ := inferInstance
  nonempty _ := ⟨Sum.inr (Classical.arbitrary _)⟩
  mult φ := Sum.elim (fun b => (O.boundaryMult b.1 φ b.2).mapDomain Prod.snd)
    fun p => (O.interiorMult φ p).mapDomain Prod.snd

/-- **The shift labels at level `n`**: the level named at every reference of a production of the
base grammar — for a boundary production the absolute level referred to, and `n + j` at shift `j` of
an interior production (zero where `n + j` is negative). -/
def levelTuple (n : ℕ) {φ : Φ} :
    ∀ p : O.baseSkeleton.Production φ, ValueTuple O.baseSkeleton (fun _ => ℕ) p
  | Sum.inl b => refLevel (O.boundaryMult b.1 φ b.2) id
  | Sum.inr p => refLevel (O.interiorMult φ p) fun j => ((n : ℤ) + j).toNat

/-- A production of the base grammar **belongs to level `n`**: a boundary production of the
boundary level `n`, or an interior production at an interior level `n ≥ n_∂`. -/
def IsLevelOf (n : ℕ) {φ : Φ} : O.baseSkeleton.Production φ → Prop
  | Sum.inl b => (b.1 : ℕ) = n
  | Sum.inr _ => O.nBd ≤ n

/-- **The kept set** of the one-counter pattern on the labelled copy of the base grammar by the
levels: at the copy `⟨φ, n⟩`, the productions belonging to level `n` (the boundary list of level
`n` below `n_∂`, the interior list above), each with the shift labels at level `n`. -/
def keptSet (x : Σ _ : Φ, ℕ) (e : ReplicatedProduction O.baseSkeleton (fun _ => ℕ) x.1) : Prop :=
  O.IsLevelOf x.2 e.1 ∧ e.2 = O.levelTuple x.2 e.1

theorem exists_keptSet (x : Σ _ : Φ, ℕ) : ∃ e, O.keptSet x e := by
  obtain ⟨φ, n⟩ := x
  by_cases hn : n < O.nBd
  · obtain ⟨b⟩ := O.boundaryNonempty n φ hn
    exact ⟨⟨Sum.inl ⟨⟨n, hn⟩, b⟩, _⟩, rfl, rfl⟩
  · exact ⟨⟨Sum.inr (Classical.arbitrary _), _⟩, not_lt.mp hn, rfl⟩

/-- The kept set is deterministic: the shift labels are read from the parent's level. -/
theorem isDeterministic_keptSet : IsDeterministic O.keptSet :=
  fun _ _ _ _ h h' => h.2.trans h'.2.symm

/-- **The synchronised skeleton of the one-counter pattern**: the masked synchronised skeleton of
the base grammar by the levels at the kept set. -/
abbrev levelCopy : CountableSkeleton (Σ _ : Φ, ℕ) :=
  keptCopy O.baseSkeleton (fun _ => ℕ) O.keptSet O.exists_keptSet

/-! ### The isomorphism with the pattern -/

/-- The copies `⟨φ, n⟩` of the labelled copy against the rules `(n, φ)` of the pattern. -/
def levelRuleEquiv : (Σ _ : Φ, ℕ) ≃ ℕ × Φ where
  toFun x := (x.2, x.1)
  invFun R := ⟨R.2, R.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A production of the pattern at `(n, φ)` as the kept production of the copy `⟨φ, n⟩` that
applies it with the shift labels at level `n`. -/
def toKept {φ : Φ} {n : ℕ} :
    (oneCounter O).Production (n, φ) → O.levelCopy.Production ⟨φ, n⟩
  | ⟨Sum.inl b, h⟩ => ⟨⟨Sum.inl ⟨⟨n, h.mp rfl⟩, b⟩, O.levelTuple n _⟩, rfl, rfl⟩
  | ⟨Sum.inr p, h⟩ => ⟨⟨Sum.inr p, O.levelTuple n _⟩,
      not_lt.mp fun hn => absurd (h.mpr hn) (by simp), rfl⟩

theorem toKept_bijective {φ : Φ} {n : ℕ} : Function.Bijective (O.toKept (φ := φ) (n := n)) := by
  constructor
  · rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
    have h' := congrArg (fun e => e.1.1) h
    rcases s₁ with b₁ | p₁ <;> rcases s₂ with b₂ | p₂ <;> dsimp only [toKept] at h'
    · obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h')).2
      rfl
    · exact absurd h' (by simp)
    · exact absurd h' (by simp)
    · obtain rfl := Sum.inr.inj h'
      rfl
  · rintro ⟨⟨⟨⟨m, hm⟩, b⟩ | p, c⟩, hl, hc⟩
    · change m = n at hl
      subst hl
      exact ⟨⟨Sum.inl b, by simpa using hm⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq hc.symm))⟩
    · change O.nBd ≤ n at hl
      exact ⟨⟨Sum.inr p, by simpa using hl⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq hc.symm))⟩

/-- The kept productions of the copy `⟨φ, n⟩` against the productions of the pattern at
`(n, φ)`. -/
def keptProductionEquiv (x : Σ _ : Φ, ℕ) :
    O.levelCopy.Production x ≃ (oneCounter O).Production (levelRuleEquiv x) :=
  (Equiv.ofBijective _ (O.toKept_bijective (φ := x.1) (n := x.2))).symm

theorem keptProductionEquiv_toKept {φ : Φ} {n : ℕ} (s : (oneCounter O).Production (n, φ)) :
    O.keptProductionEquiv ⟨φ, n⟩ (O.toKept s) = s :=
  (Equiv.ofBijective _ (O.toKept_bijective (φ := φ) (n := n))).symm_apply_apply s

open Classical in
theorem copyMult_some_eq_card {R : Φ}
    (e : ReplicatedProduction O.baseSkeleton (fun _ => ℕ) R) (ψ : Φ) (m : ℕ) :
    copyMult O.baseSkeleton (fun _ => ℕ) e (some ⟨ψ, m⟩) =
      (Finset.univ.filter fun z => z.1.1 = ψ ∧ e.2 z = m).card := by
  rw [copyMult_apply]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, refTarget, Option.some.injEq,
    Sigma.mk.injEq, heq_eq_eq]

/-- **The reference multisets agree**: the kept production of `⟨φ, n⟩` over a production `s` of the
pattern at `(n, φ)` references the copy `⟨ψ, m⟩` exactly as often as `s` references `(m, ψ)`. -/
theorem mult_toKept {φ : Φ} {n : ℕ} (s : (oneCounter O).Production (n, φ)) (ψ : Φ) (m : ℕ) :
    O.levelCopy.mult ⟨φ, n⟩ (O.toKept s) ⟨ψ, m⟩ = (oneCounter O).mult (n, φ) s (m, ψ) := by
  classical
  rw [keptCopy_mult_apply]
  rcases s with ⟨b | p, h⟩
  · rw [toKept, copyMult_some_eq_card]
    refine (card_filter_refLevel (O.boundaryMult n φ b) id ψ m).trans ?_
    have hid : (fun y : ℕ × Φ => (id y.1, y.2)) = id := funext fun _ => rfl
    rw [hid, Finsupp.mapDomain_id]
    rfl
  · rw [toKept, copyMult_some_eq_card]
    have hn : O.nBd ≤ n := not_lt.mp fun hn => absurd (h.mpr hn) (by simp)
    refine (card_filter_refLevel (O.interiorMult φ p) (fun j => ((n : ℤ) + j).toNat) ψ m).trans ?_
    have hm : ((m, ψ) : ℕ × Φ) = (fun y : ℤ × Φ => (((n : ℤ) + y.1).toNat, y.2))
        ((m : ℤ) - n, ψ) := by simp
    conv_lhs => rw [hm]
    rw [Finsupp.mapDomain_apply' {y : ℤ × Φ | -(n : ℤ) ≤ y.1}]
    · rfl
    · intro y hy
      have := O.neg_nBd_le_shift φ p y (Finsupp.mem_support_iff.mp hy)
      change -(n : ℤ) ≤ y.1
      omega
    · intro y hy y' hy' hyy
      simp only [Prod.mk.injEq] at hyy
      have h1 := Int.toNat_of_nonneg (show 0 ≤ (n : ℤ) + y.1 by simp at hy; omega)
      have h2 := Int.toNat_of_nonneg (show 0 ≤ (n : ℤ) + y'.1 by simp at hy'; omega)
      exact Prod.ext (by omega) hyy.2
    · change -(n : ℤ) ≤ (m : ℤ) - n
      omega

/-- **The one-counter pattern is the masked synchronised skeleton of its base grammar by the
levels**: the copy `⟨φ, n⟩` is the rule `(n, φ)`, the kept productions are the productions of the
pattern, with the same references. -/
def keptCopyIso : SkeletonRuleIso O.levelCopy (oneCounter O) :=
  SkeletonRuleIso.ofMultEq levelRuleEquiv O.keptProductionEquiv fun x e y => by
    obtain ⟨φ, n⟩ := x
    obtain ⟨ψ, m⟩ := y
    obtain ⟨s, rfl⟩ := (O.toKept_bijective (φ := φ) (n := n)).2 e
    rw [keptProductionEquiv_toKept]
    exact (O.mult_toKept s ψ m).symm

theorem keptCopyIso_ruleEquiv (x : Σ _ : Φ, ℕ) : O.keptCopyIso.ruleEquiv x = (x.2, x.1) := rfl

/-! ### Laws: the named law of the kept table -/

/-- **The level rows of a row function `Q` of the pattern** on the replicated productions of the
labelled copy: `Q` read at the rule `(n, φ)` on a kept production of `⟨φ, n⟩`, and `0` off the
kept set. -/
def levelRow (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (x : Σ _ : Φ, ℕ)
    (e : ReplicatedProduction O.baseSkeleton (fun _ => ℕ) x.1) : ℝ≥0∞ :=
  open Classical in
  if h : O.keptSet x e then Q (levelRuleEquiv x) (O.keptProductionEquiv x ⟨e, h⟩) else 0

/-- **The kept table of a row function `Q` of the pattern** on the rooted labelled copy of the base
grammar by the levels, at the start index `s` with the start weight `π`: `Q` on the kept
productions, `0` elsewhere. -/
abbrev levelTable (s : Φ) (π : ℕ → ℝ≥0∞) (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) :
    ∀ x, (rootedCopy O.baseSkeleton (fun _ => ℕ) s).Production x → ℝ≥0∞ :=
  keptTable O.keptSet s π (O.levelRow Q)

theorem levelRow_kept (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (R : Σ _ : Φ, ℕ)
    (e : O.levelCopy.Production R) :
    Q (O.keptCopyIso.ruleEquiv R) (O.keptCopyIso.productionEquiv R e) = O.levelRow Q R e.1 := by
  classical
  rw [levelRow, dif_pos e.2]
  rfl

/-- **The tree totals of the kept table are the pattern's**: `Z(⟨φ, n⟩) = q_Q(n, φ)`, the
tree total of `Q` at `(n, φ)`; any row function. -/
theorem extinctionVector_levelTable (s : Φ) (π : ℕ → ℝ≥0∞)
    (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ : Φ) (n : ℕ) :
    (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionVector (O.levelTable s π Q)
        (some ⟨φ, n⟩) = (oneCounter O).extinctionVector Q (n, φ) := by
  rw [extinctionVector_keptTable_some]
  exact (O.keptCopyIso.extinctionVector_ruleEquiv (O.levelRow_kept Q) ⟨φ, n⟩).symm

/-- **The named-law rows of the kept table are the conditioned rows of the pattern's row
function**: at the kept production over a production `p` of `(n, φ)` the row is
`Q(p)·Π q(children)/q(n, φ)`, `q` the tree total of `Q`; any row function. -/
theorem extinctionDualRows_levelTable (s : Φ) (π : ℕ → ℝ≥0∞)
    (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (x : Σ _ : Φ, ℕ)
    (e : O.levelCopy.Production x) :
    (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionDualRows (O.levelTable s π Q)
        (some x) e.1 =
      (oneCounter O).extinctionDualRows Q (levelRuleEquiv x) (O.keptProductionEquiv x e) := by
  rw [extinctionDualRows_keptTable_some]
  exact (O.keptCopyIso.extinctionDualRows_ruleEquiv (O.levelRow_kept Q) x e).symm

/-- **The named law of the kept table against the pattern's law** (any law `Q` of the pattern, any
start index and start weight): the tree total at `⟨φ, n⟩` is `q(n, φ)`; the named-law row at the
kept production over `p` is the conditioned row `Q(p)·Π q/q(n, φ)` and vanishes off the kept set;
and these rows are the rows of `Q` itself at every kept production exactly when `Q` finishes. -/
theorem levelTable_namedLaw (s : Φ) (π : ℕ → ℝ≥0∞) (Q : (oneCounter O).ProperLaw) :
    (∀ φ n, (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionVector
        (O.levelTable s π Q.rows) (some ⟨φ, n⟩) = (oneCounter O).extinctionVector Q.rows (n, φ)) ∧
    (∀ x (e : O.levelCopy.Production x),
      (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionDualRows (O.levelTable s π Q.rows)
          (some x) e.1 =
        (oneCounter O).extinctionDualRows Q.rows (levelRuleEquiv x) (O.keptProductionEquiv x e)) ∧
    (∀ x e, ¬ O.keptSet x e →
      (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionDualRows (O.levelTable s π Q.rows)
        (some x) e = 0) ∧
    ((∀ x (e : O.levelCopy.Production x),
      (rootedCopy O.baseSkeleton (fun _ => ℕ) s).extinctionDualRows (O.levelTable s π Q.rows)
          (some x) e.1 = Q.rows (levelRuleEquiv x) (O.keptProductionEquiv x e)) ↔
      (oneCounter O).IsFinishing Q.rows) := by
  refine ⟨O.extinctionVector_levelTable s π Q.rows, O.extinctionDualRows_levelTable s π Q.rows,
    fun x e he =>
      extinctionDualRows_keptTable_of_not (κ := O.keptSet) s π (O.levelRow Q.rows) x e he, ?_⟩
  rw [← extinctionDualRows_eq_rows_iff_isFinishing]
  constructor
  · intro h
    funext R p
    obtain ⟨x, rfl⟩ := levelRuleEquiv.surjective R
    obtain ⟨e, rfl⟩ := (O.keptProductionEquiv x).surjective p
    rw [← O.extinctionDualRows_levelTable s π, h]
  · intro h x e
    rw [O.extinctionDualRows_levelTable, h]

/-! ### Runs: the derivations of the pattern -/

/-- **Derivations of the pattern are derivations of the base grammar with a run** (at every level
`n` and index `φ`, any start index `s` of the copy): a bijection from the derivations of the pattern
from `(n, φ)` onto the pairs (derivation `τ` of the base grammar from `φ`, run of the kept set on
`τ` from level `n`) keeping the node count, the first component being the forgotten derivation;
runs are unique; and the run-mass size bound holds from every copy for every table on the base
grammar. -/
theorem oneCounter_runs (s : Φ) :
    (∀ (φ : Φ) (n : ℕ), ∃ f : (oneCounter O).Derivation (n, φ) ≃
        Σ τ : O.baseSkeleton.Derivation φ, Run O.keptSet s τ n,
      ∀ σ, (f σ).1 = forget s (keptEmbed s ((O.keptCopyIso.derivationEquiv ⟨φ, n⟩).symm σ)) ∧
        (f σ).1.nodeCount = σ.nodeCount) ∧
    (∀ (φ : Φ) (τ : O.baseSkeleton.Derivation φ) (n : ℕ), Subsingleton (Run O.keptSet s τ n)) ∧
    ∀ (π : ℕ → ℝ≥0∞) (w : ∀ φ, O.baseSkeleton.Production φ → ℝ≥0∞) (φ : Φ) (n : ℕ),
      ∑' τ' : (rootedCopy O.baseSkeleton (fun _ => ℕ) s).Derivation (some ⟨φ, n⟩),
          (rootedCopy O.baseSkeleton (fun _ => ℕ) s).derivMass
            (productTable (fun _ => ℕ) s w (keptTable O.keptSet s π 1)) τ' *
              (τ'.nodeCount : ℝ≥0∞) ≤
        ∑' τ : O.baseSkeleton.Derivation φ, O.baseSkeleton.derivMass w τ * (τ.nodeCount : ℝ≥0∞) :=
  by
  refine ⟨fun φ n => ⟨(O.keptCopyIso.derivationEquiv ⟨φ, n⟩).symm.trans
    (runEquiv (κ := O.keptSet) (hκ := O.exists_keptSet) s φ n),
    fun σ => ⟨rfl, ?_⟩⟩, fun φ τ n => run_subsingleton O.isDeterministic_keptSet s τ n,
    fun π w φ n => tsum_derivMass_mul_nodeCount_productTable_keptTable_le
      O.isDeterministic_keptSet s π w φ n⟩
  change (forget s (keptEmbed s ((O.keptCopyIso.derivationEquiv ⟨φ, n⟩).symm σ))).nodeCount = _
  rw [nodeCount_forget_keptEmbed]
  conv_rhs => rw [← (O.keptCopyIso.derivationEquiv ⟨φ, n⟩).apply_symm_apply σ]
  rw [SkeletonRuleIso.derivationEquiv_apply]
  exact (O.keptCopyIso.nodeCount_mapDerivation _).symm

/-- **The one-counter pattern is a synchronised grammar** (the skeleton sentence): it is
isomorphic to the masked synchronised skeleton of its base grammar by the levels `ℕ` at the kept
set of shift labels, the copy `⟨φ, n⟩` going to the rule `(n, φ)`. -/
theorem oneCounter_isSynchronised :
    ∃ e : SkeletonRuleIso O.levelCopy (oneCounter O), ∀ x, e.ruleEquiv x = (x.2, x.1) :=
  ⟨O.keptCopyIso, O.keptCopyIso_ruleEquiv⟩

/-! ### The one-rule projection -/

/-- A derivation of the one-rule projection read in the base grammar: every production is the
interior production it copies. -/
def projectionToBase {φ : Φ} : O.oneRuleProjection.Derivation φ → O.baseSkeleton.Derivation φ :=
  Derivation.mapProduction (G₁ := O.oneRuleProjection) (G₂ := O.baseSkeleton)
    (fun _ p => Sum.inr p) fun _ _ => rfl

/-- The interior copies `⟨φ, n⟩`, `n ≥ n_∂`. -/
def interiorCopies : Set (Σ _ : Φ, ℕ) := {x | O.nBd ≤ x.2}

theorem projectionToBase_node {φ : Φ} (p : O.InteriorProduction φ)
    (ch : ∀ S, Fin (O.oneRuleProjection.mult φ p S) → O.oneRuleProjection.Derivation S) :
    O.projectionToBase (.node p ch) =
      .node (G := O.baseSkeleton) (Sum.inr p) fun S i => O.projectionToBase (ch S i) := rfl

/-- **The forgotten image lies in the one-rule projection exactly for the derivations that stay in
the interior**: a derivation of the synchronised skeleton of the pattern stays at interior levels
iff forgetting its levels gives (the reading in the base grammar of) a derivation of the one-rule
projection. -/
theorem staysIn_iff_exists_projectionToBase (s : Φ) {x : Σ _ : Φ, ℕ}
    (σ : O.levelCopy.Derivation x) :
    σ.StaysIn O.interiorCopies ↔
      ∃ τ : O.oneRuleProjection.Derivation x.1,
        O.projectionToBase τ = forget s (keptEmbed s σ) := by
  classical
  induction σ with
  | @node x e ch ih =>
    rw [Derivation.staysIn_node, forget_keptEmbed_node]
    rcases e with ⟨⟨b | p, c⟩, hl, hc⟩
    · have hb : (b.1 : ℕ) < O.nBd := b.1.2
      change (b.1 : ℕ) = x.2 at hl
      refine ⟨fun h => absurd h.1 (by change ¬ O.nBd ≤ x.2; omega), ?_⟩
      rintro ⟨⟨p', ch'⟩, h⟩
      exact absurd (Derivation.node.inj h).1 (by simp)
    · change O.nBd ≤ x.2 at hl
      constructor
      · intro h
        have hz := fun z : Σ S : (O.baseSkeleton.mult x.1 (Sum.inr p)).support,
            Fin (O.baseSkeleton.mult x.1 (Sum.inr p) S) =>
          (ih _ _).mp (h.2 ⟨z.1.1, c z⟩ (fiberEquiv (G := O.baseSkeleton) (Φ := fun _ => ℕ)
            ⟨Sum.inr p, c⟩ (some ⟨z.1.1, c z⟩) ⟨z, rfl⟩))
        choose τz hτz using hz
        refine ⟨.node (G := O.oneRuleProjection) p fun S i =>
          τz ⟨⟨S, Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩,
            i⟩, ?_⟩
        rw [projectionToBase_node]
        congr 1
        funext S i
        simp only [CountableSkeleton.childrenEquiv, Equiv.coe_fn_symm_mk,
          dif_pos (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2)))]
        exact hτz _
      · rintro ⟨⟨p', ch'⟩, h⟩
        have h' : Derivation.node (G := O.baseSkeleton) (R := x.1) (Sum.inr p')
            (fun S i => O.projectionToBase (ch' S i)) = _ := h
        obtain ⟨hp, hch⟩ := Derivation.node.inj h'
        obtain rfl : p' = p := Sum.inr.inj hp
        have hch := eq_of_heq hch
        refine ⟨hl, ?_⟩
        refine forall_keptChild (κ := O.keptSet) (hκ := O.exists_keptSet) (x := x) _
          (P := fun y k => (ch y k).StaysIn O.interiorCopies) fun z => ?_
        refine (ih _ _).mpr ⟨ch' z.1.1 z.2, ?_⟩
        have := congrFun (congrFun hch z.1.1) z.2
        simp only [CountableSkeleton.childrenEquiv, Equiv.coe_fn_symm_mk, dif_pos z.1.2] at this
        exact this

/-- From a level at least `n_∂` times its height, the base reading of a derivation of the one-rule
projection has a run of the kept set (nonzero run mass). -/
theorem fiberMass_projectionToBase_ne_zero (s : Φ) (π : ℕ → ℝ≥0∞) {φ : Φ}
    (τ : O.oneRuleProjection.Derivation φ) (n : ℕ) (hn : O.nBd * τ.height ≤ n) :
    fiberMass s (keptTable O.keptSet s π 1) (O.projectionToBase τ) n ≠ 0 := by
  classical
  induction τ generalizing n with
  | @node φ p ch ih =>
    have h1 : 1 ≤ (Derivation.node (G := O.oneRuleProjection) p ch).height :=
      Derivation.one_le_height _
    change fiberMass (Φ := fun _ => ℕ) s (keptTable O.keptSet s π 1)
      (Derivation.node (G := O.baseSkeleton) (R := φ) (Sum.inr p)
        fun S i => O.projectionToBase (ch S i)) n ≠ 0
    erw [fiberMass_node, Ne, ENNReal.tsum_eq_zero, not_forall]
    refine ⟨O.levelTuple n (Sum.inr p), ?_⟩
    have hk : O.keptSet ⟨φ, n⟩ ⟨Sum.inr p, O.levelTuple n (Sum.inr p)⟩ :=
      ⟨show O.nBd ≤ n by nlinarith, rfl⟩
    erw [keptTable_some, if_pos hk]
    rw [Pi.one_apply, Pi.one_apply, one_mul, Finset.prod_eq_zero_iff, not_exists]
    · rintro z ⟨-, hz⟩
      refine ih z.1.1 z.2 _ ?_ hz
      have hlt := Derivation.height_child_lt (G := O.oneRuleProjection) p ch z.1.1 z.2
      have hj := O.neg_nBd_le_shift φ p _ (Finsupp.mem_support_iff.mp
        (levelRefEquiv (O.interiorMult φ p) z).1.2)
      have hm : O.nBd * ((ch z.1.1 z.2).height + 1) ≤
          O.nBd * (Derivation.node (G := O.oneRuleProjection) p ch).height :=
        Nat.mul_le_mul_left _ hlt
      change O.nBd * (ch z.1.1 z.2).height ≤
        ((n : ℤ) + (levelRefEquiv (O.interiorMult φ p) z).1.1.1).toNat
      rw [Nat.mul_succ] at hm
      omega

/-- **Every derivation of the one-rule projection is a forgotten image** of a derivation of the
synchronised skeleton of the pattern that stays in the interior, from the level `n_∂` times its
height. -/
theorem exists_staysIn_forget_eq_projectionToBase (s : Φ) {φ : Φ}
    (τ : O.oneRuleProjection.Derivation φ) :
    ∃ (n : ℕ) (σ : O.levelCopy.Derivation ⟨φ, n⟩), σ.StaysIn O.interiorCopies ∧
      forget s (keptEmbed s σ) = O.projectionToBase τ := by
  obtain ⟨⟨τ', hf, hk⟩⟩ := nonempty_run_of_fiberMass_ne_zero (κ := O.keptSet) s 0
    (O.projectionToBase τ) (O.nBd * τ.height)
    (O.fiberMass_projectionToBase_ne_zero s 0 τ _ le_rfl)
  obtain ⟨σ, rfl⟩ := exists_keptEmbed_eq (hκ := O.exists_keptSet) s τ' hk
  exact ⟨_, σ, (O.staysIn_iff_exists_projectionToBase s σ).mpr ⟨τ, hf.symm⟩, hf⟩

/-- **The one-rule projection is the forgotten image only of the derivations that stay in the
interior** (the projection sentence, at any start index `s` of the copy): a derivation of the
synchronised skeleton of the pattern forgets into the one-rule projection exactly when it stays at
interior levels; forgetting is injective from every copy; and every derivation of the one-rule
projection is so obtained from some level. -/
theorem oneRuleProjection_forgottenImage (s : Φ) :
    (∀ x (σ : O.levelCopy.Derivation x), σ.StaysIn O.interiorCopies ↔
      ∃ τ : O.oneRuleProjection.Derivation x.1, O.projectionToBase τ = forget s (keptEmbed s σ)) ∧
    (∀ x, Function.Injective fun σ : O.levelCopy.Derivation x => forget s (keptEmbed s σ)) ∧
    ∀ (φ : Φ) (τ : O.oneRuleProjection.Derivation φ), ∃ (n : ℕ) (σ : O.levelCopy.Derivation ⟨φ, n⟩),
      σ.StaysIn O.interiorCopies ∧ forget s (keptEmbed s σ) = O.projectionToBase τ :=
  ⟨fun _ σ => O.staysIn_iff_exists_projectionToBase s σ,
    fun _ => forget_keptEmbed_injective O.isDeterministic_keptSet s,
    fun _ τ => O.exists_staysIn_forget_eq_projectionToBase s τ⟩

/-! ### The synchronised grammar at a start copy -/

/-- **The synchronised grammar at a start copy is the pattern's productive part**: where the start
copy `⟨φ, n⟩` and the start rule `(n, φ)` have a nonzero tree total at the unit table, the narrowed
part of the masked synchronised skeleton from `⟨φ, n⟩` at the unit table is isomorphic to the part
of the pattern reachable and productive from `(n, φ)`, its narrowed part at the unit table. -/
theorem nonempty_iso_synchronisedGrammar (x₀ : Σ _ : Φ, ℕ)
    (hs : O.levelCopy.extinctionVector (fun _ _ => 1) x₀ ≠ 0)
    (hs' : (oneCounter O).extinctionVector (fun _ _ => 1) (x₀.2, x₀.1) ≠ 0) :
    Nonempty (SkeletonRuleIso (O.levelCopy.narrowPart (fun _ _ => 1) x₀ hs)
      ((oneCounter O).narrowPart (fun _ _ => 1) (x₀.2, x₀.1) hs')) :=
  ⟨O.keptCopyIso.livePartIso (fun R p => O.keptCopyIso.productiveTable_ruleEquiv
    (ω := fun _ _ => 1) (ω' := fun _ _ => 1) (fun _ _ => rfl) R p) x₀
    (extinctionVector_ne_zero_of_isLive_productiveTable hs)
    (extinctionVector_ne_zero_of_isLive_productiveTable hs')⟩

/-- **The one-counter pattern is the synchronised grammar of its base grammar at the levels** (the
first sentence whole): the masked synchronised skeleton of the base grammar (one rule per index,
the boundary productions of every boundary level and the interior lists) by the levels `ℕ`, at the
kept set of shift labels (boundary lists below `n_∂`, interior lists above), is isomorphic to the
pattern, the copy `⟨φ, n⟩` going to `(n, φ)`; and at every productive start `(n, φ)` both starts
have a nonzero tree total at the unit table and the synchronised grammar — the narrowed part of
that skeleton from `⟨φ, n⟩` at the unit table — is isomorphic to the part of the pattern reachable
and productive from `(n, φ)`, the narrowed part of the pattern from `(n, φ)` at the unit table. -/
theorem oneCounter_isSynchronisedGrammar_narrowPart :
    (∃ e : SkeletonRuleIso O.levelCopy (oneCounter O), ∀ x, e.ruleEquiv x = (x.2, x.1)) ∧
    ∀ (φ : Φ) (n : ℕ), (oneCounter O).IsProductive (n, φ) →
      ∃ hs hs', Nonempty (SkeletonRuleIso
        (O.levelCopy.narrowPart (fun _ _ => 1) ⟨φ, n⟩ hs)
        ((oneCounter O).narrowPart (fun _ _ => 1) (n, φ) hs')) := by
  refine ⟨O.oneCounter_isSynchronised, fun φ n hs => ?_⟩
  have h1 : (oneCounter O).extinctionVector (fun _ _ => (1 : ℝ≥0∞)) (n, φ) ≠ 0 :=
    (extinctionVector_pos (fun _ _ => one_ne_zero) hs).ne'
  have h2 : O.levelCopy.extinctionVector (fun _ _ => (1 : ℝ≥0∞)) ⟨φ, n⟩ ≠ 0 := by
    rwa [← O.keptCopyIso.extinctionVector_ruleEquiv (Q := fun _ _ => (1 : ℝ≥0∞))
      (Q' := fun _ _ => (1 : ℝ≥0∞)) (fun _ _ => rfl) ⟨φ, n⟩]
  exact ⟨h2, h1, O.nonempty_iso_synchronisedGrammar ⟨φ, n⟩ h2 h1⟩

/-- **A productive pattern reached from its start is the synchronised grammar there**: when every
rule of the pattern is productive and reached from `(n, φ)`, the start copy `⟨φ, n⟩` has a nonzero
tree total at the unit table and the narrowed part from it (the synchronised grammar) is
isomorphic to the whole pattern. -/
theorem nonempty_iso_synchronisedGrammar_of_productive {φ : Φ} {n : ℕ}
    (hG : (oneCounter O).Productive) (hpre : (oneCounter O).IsPreconditioned (n, φ)) :
    ∃ hs, Nonempty (SkeletonRuleIso (O.levelCopy.narrowPart (fun _ _ => 1) ⟨φ, n⟩ hs)
      (oneCounter O)) := by
  obtain ⟨hs, _, ⟨e₁⟩⟩ := O.oneCounter_isSynchronisedGrammar_narrowPart.2 φ n (hG (n, φ))
  obtain ⟨_, ⟨e₂⟩⟩ := nonempty_iso_productivePart_of_productive hG hpre
  exact ⟨hs, ⟨e₁.trans e₂⟩⟩

end OneCounterPattern

end PricedGrammars

end
