/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PricedGrammars.Countable.Law
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# One-counter patterns: levels, a boundary, and productions copied by a level shift

A *one-counter pattern* (coined, after one-counter automata) has rules `R_n` at levels `n ≥ 0`,
possibly several at each level, told apart by an *index* `φ` in a type `Φ`; the rule `R_n` at
index `φ` is the pair `(n, φ)`. Below the *boundary* `n_∂ ≥ 1` each rule has its own finite list
of productions; at every *interior* level `n ≥ n_∂` the productions of the rule at index `φ` are
copies of one finite list, a production `p` referencing the rule `(n + j, ψ)` exactly `c_p(j, ψ)`
times for finitely many shifts `j ∈ ℤ` and indices `ψ`. When `Φ` has one element there is one rule
per level; with several rules per level the pattern is a branching walk on a strip.

The module builds the skeleton, the homogeneity predicates (a row function — a charge, a profile,
the rows of a law — the same at every interior level), the shapes (single-shift, degenerate
interior), the largest downward and upward shifts, the scalar series of an index (the shift
polynomial `shp_p`, the share series `shr`, the interior mean `mp`, its infimum `mp_min` over
`𝔷 ≥ 1` and the interior drift `mp′(1)`), and the one-rule projection.

## Main definitions

* `PricedGrammars.OneCounterPattern` — the data: `nBd`, the boundary and interior production
  types, the boundary reference multisets at absolute levels and the interior reference multisets at
  relative levels.
* `PricedGrammars.CountableSkeleton.oneCounter` — the one-counter pattern as a countable skeleton
  on the rules `ℕ × Φ`.
* `OneCounterPattern.interiorMultAt`, `OneCounterPattern.interiorProd`,
  `OneCounterPattern.interiorEquiv`, `OneCounterPattern.interiorRow` — the reference multiset of an
  interior production at a level, an interior production as a production of the skeleton, the
  interior productions of a rule as the interior list, and a row function read at level `n_∂`.
* `OneCounterPattern.boundaryEquiv` — the boundary list of `(n, φ)` as its productions, `n < n_∂`.
* `OneCounterPattern.IsLevelHomogeneous`, `OneCounterPattern.IsShareHomogeneous`,
  `OneCounterPattern.IsLawHomogeneous` — homogeneity of a row function, of a charge and a profile
  together, and of a law.
* `OneCounterPattern.IsSingleShift`, `OneCounterPattern.IsDegenerateInterior`,
  `OneCounterPattern.downShift`, `OneCounterPattern.upShift` — the shapes and the extreme shifts
  `j_dn`, `j_up`.
* `OneCounterPattern.shiftPolynomial`, `OneCounterPattern.shareHarmonic`,
  `OneCounterPattern.interiorMean`, `OneCounterPattern.interiorMeanMin`,
  `OneCounterPattern.interiorDrift` — `shp_p`, `shr`, `mp`, `mp_min`, `mp′(1)` at an index.
* `OneCounterPattern.oneRuleProjection` — the one-rule projection: one rule per index, every
  interior reference `⟨R_{n+j}⟩` at index `ψ` read as the rule `ψ`.

## Main results

* `OneCounterPattern.mult_interiorProd_apply` — the interior production `p` at level `n ≥ n_∂`
  references `(m, ψ)` exactly `c_p(m − n, ψ)` times.
* `OneCounterPattern.neg_downShift_le`, `OneCounterPattern.le_upShift` — every interior shift lies
  in `[−j_dn, j_up]`; finitely many rules per level.
* `OneCounterPattern.shiftPolynomial_one` — `shp_p(1) = |p|`.
* `OneCounterPattern.continuousOn_interiorMean`, `OneCounterPattern.continuousOn_shareHarmonic` —
  `mp` is continuous on `𝔷 > 0`, and so is `shr` when no interior production of the index is
  terminal.
* `OneCounterPattern.hasDerivAt_interiorMean_one` — `mp′(1)` is the interior drift.
* `OneCounterPattern.interiorMeanMin_le` — `mp_min ≤ mp(𝔷)` at every `𝔷 ≥ 1`.
* `OneCounterPattern.exists_interiorMean_eq_interiorMeanMin` — when some interior production of
  positive mass has a reference at a positive shift, the infimum `mp_min` is attained on
  `[1, ∞)`.

## Modeling decisions

* **One constructor on `ℕ × Φ`.** The pattern is the data structure `OneCounterPattern Φ` and
  the skeleton `CountableSkeleton.oneCounter O`, as a chain grammar is `CountableSkeleton.chain`.
  The productions of `(n, φ)` are the subtype of `B n φ ⊕ I φ` on which "is a boundary
  production" agrees with `n < n_∂`, so no type depends on a decided `if`; the boundary types are
  read only below `n_∂` (their values above it are ignored).
* **Interior reference multisets at relative levels.** An interior production carries its reference
  multiset `c_p : ℤ × Φ →₀ ℕ` over (shift, index); its reference multiset at level `n` is pulled
  back along `(m, ψ) ↦ (m − n, ψ)`. The field `neg_nBd_le_shift` asks every shift to be at least
  `−n_∂`, which is exactly the condition that no interior production references a level below `0`
  (the lowest interior level is `n_∂`); so nothing is dropped by the pull-back.
* **Rows read at the lowest interior level.** `interiorRow f` reads a row function at level
  `n_∂`; homogeneity says every interior level reads the same row. Charges, profiles and law rows
  are row functions of the skeleton, so one predicate serves all three.
* **Finitely many rules per level.** The structure allows any index type; the extreme shifts and
  every statement that takes a maximum over the indices carry `[Fintype Φ]` on the declaration.
* **Real series at an index.** `shp`, `shr`, `mp`, `mp_min` and the drift are real-valued
  functions of `𝔷 : ℝ` (integer powers), the shares and law entries read through `toReal`
  (finite at a profile and at a law). At an index `φ` the series sum over the productions of the
  index and read the shifts of the references of every index: with one rule per level they are
  scalar series; with several they are the row sums of the matrix over the indices
  `A(𝔷)_{φψ} = Σ_p Q(p) Σ_j c_p(j, ψ) 𝔷^j`, which is not built.
* **Junk values.** `shareHarmonic` divides by `shp_p(𝔷)`, which is `0` at a terminal production;
  real division by zero gives `0`, so a terminal production adds nothing (the series is read only
  where the index has no interior terminal production). `mp_min` is the real infimum over
  `[1, ∞)`, bounded below by `0` at every row of nonnegative entries.

## Scope

* Nothing is proved here about the pricing, the laws or finishing (the pricing is read in
  `OneCounterPattern.oneCounter_pricing_recurrence` and the theorems beside it).
* The several-rule matrix forms of `mp`, `shr` and the drift are not built; nor is the
  boundaryless pattern on `ℤ`, nor any relation to the walk skeletons or to the counter
  skeleton of the labelled copy.
* `mp_min` is an infimum: without an interior upward shift of positive mass it need not be
  attained (`OneCounterPattern.OneCounterWitness.descent_interiorMeanMin`, where
  `mp(𝔷) = 1/𝔷 + 1/2`), and attainment is proved only under that hypothesis.

## Tags

one-counter pattern, branching random walk on a strip, quasi-birth–death process, level shift,
countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v

/-- A **one-counter pattern**: rules `R_n` at levels `n ≥ 0` and indices in `Φ`; below the boundary
`n_∂ = nBd ≥ 1` each rule `(n, φ)` has its own finite nonempty list `BoundaryProduction n φ` of
productions with reference multisets at absolute levels; at every interior level `n ≥ n_∂` the rule
`(n, φ)` has a copy of one finite nonempty list `InteriorProduction φ`, a production `p` referencing
`(n + j, ψ)` exactly `interiorMult φ p (j, ψ)` times, every shift at least `−n_∂`. -/
structure OneCounterPattern (Φ : Type v) where
  /-- The boundary `n_∂`: levels below it are boundary levels. -/
  nBd : ℕ
  /-- There is at least one boundary level. -/
  one_le_nBd : 1 ≤ nBd
  /-- The productions of the boundary rule `(n, φ)`, read for `n < nBd` only. -/
  BoundaryProduction : ℕ → Φ → Type u
  /-- The interior list of productions at index `φ`, copied at every interior level. -/
  InteriorProduction : Φ → Type u
  /-- Each boundary list is finite. -/
  boundaryFinite : ∀ n φ, Finite (BoundaryProduction n φ)
  /-- Each boundary rule has a production. -/
  boundaryNonempty : ∀ n φ, n < nBd → Nonempty (BoundaryProduction n φ)
  /-- Each interior list is finite. -/
  interiorFintype : ∀ φ, Fintype (InteriorProduction φ)
  /-- Each interior list is nonempty. -/
  interiorNonempty : ∀ φ, Nonempty (InteriorProduction φ)
  /-- The reference multiset of a boundary production: references at absolute levels. -/
  boundaryMult : ∀ n φ, BoundaryProduction n φ → (ℕ × Φ) →₀ ℕ
  /-- The reference multiset of an interior production: `interiorMult φ p (j, ψ)` references at
shift `j` and index `ψ`. -/
  interiorMult : ∀ φ, InteriorProduction φ → (ℤ × Φ) →₀ ℕ
  /-- No interior reference falls below level `0`: every shift is at least `−n_∂`. -/
  neg_nBd_le_shift : ∀ φ (p : InteriorProduction φ) (y : ℤ × Φ), interiorMult φ p y ≠ 0 →
    -(nBd : ℤ) ≤ y.1

namespace OneCounterPattern

attribute [instance] boundaryFinite interiorFintype interiorNonempty

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-- The **relative position** `(m − n, ψ)` of the rule `(m, ψ)` seen from level `n`. -/
def relPos (n : ℕ) (S : ℕ × Φ) : ℤ × Φ := ((S.1 : ℤ) - n, S.2)

theorem relPos_injective (n : ℕ) : Function.Injective (relPos (Φ := Φ) n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [relPos, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at h
  rw [h.1, h.2]

/-- The **reference multiset of the interior production `p` at level `n`**: `p` references `(m, ψ)`
exactly `c_p(m − n, ψ)` times. -/
def interiorMultAt (n : ℕ) {φ : Φ} (p : O.InteriorProduction φ) : (ℕ × Φ) →₀ ℕ :=
  Finsupp.comapDomain (relPos n) (O.interiorMult φ p) (relPos_injective n).injOn

@[simp]
theorem interiorMultAt_apply (n : ℕ) {φ : Φ} (p : O.InteriorProduction φ) (S : ℕ × Φ) :
    O.interiorMultAt n p S = O.interiorMult φ p ((S.1 : ℤ) - n, S.2) := rfl

end OneCounterPattern

namespace CountableSkeleton

variable {Φ : Type v}

/-- **The one-counter pattern** as a countable skeleton on the rules `ℕ × Φ`: the rule `(n, φ)` has
the boundary productions `BoundaryProduction n φ` when `n < n_∂` and the interior productions
`InteriorProduction φ` otherwise, an interior production `p` at level `n` referencing `(m, ψ)`
exactly `c_p(m − n, ψ)` times. -/
abbrev oneCounter (O : OneCounterPattern.{u} Φ) : CountableSkeleton (ℕ × Φ) where
  Production R :=
    {s : O.BoundaryProduction R.1 R.2 ⊕ O.InteriorProduction R.2 // (s.isLeft ↔ R.1 < O.nBd)}
  countable _ := inferInstance
  nonempty R := by
    by_cases h : R.1 < O.nBd
    · obtain ⟨b⟩ := O.boundaryNonempty R.1 R.2 h
      exact ⟨⟨Sum.inl b, by simpa using h⟩⟩
    · obtain ⟨p⟩ := O.interiorNonempty R.2
      exact ⟨⟨Sum.inr p, by simpa using h⟩⟩
  mult R s := Sum.elim (O.boundaryMult R.1 R.2) (O.interiorMultAt R.1) s.1

end CountableSkeleton

namespace OneCounterPattern

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-- An **interior production** `p` of the list at index `φ`, as a production of the rule `(n, φ)`
at an interior level `n ≥ n_∂`. -/
def interiorProd {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ) :
    (CountableSkeleton.oneCounter O).Production (n, φ) :=
  ⟨Sum.inr p, by simpa using hn⟩

/-- At an interior level the productions of `(n, φ)` are the interior list at index `φ`. -/
def interiorEquiv {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) :
    O.InteriorProduction φ ≃ (CountableSkeleton.oneCounter O).Production (n, φ) where
  toFun := O.interiorProd hn
  invFun s := match s with
    | ⟨Sum.inl _, h⟩ => absurd (h.mp rfl) (by simpa using hn)
    | ⟨Sum.inr p, _⟩ => p
  left_inv _ := rfl
  right_inv s := by
    match s with
    | ⟨Sum.inl _, h⟩ => exact absurd (h.mp rfl) (by simpa using hn)
    | ⟨Sum.inr _, _⟩ => rfl

@[simp]
theorem interiorEquiv_apply {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ) :
    O.interiorEquiv hn φ p = O.interiorProd hn p := rfl

/-- At a boundary level `n < n_∂` the productions of `(n, φ)` are the boundary list. -/
def boundaryEquiv {n : ℕ} (hn : n < O.nBd) (φ : Φ) :
    O.BoundaryProduction n φ ≃ (CountableSkeleton.oneCounter O).Production (n, φ) where
  toFun b := ⟨Sum.inl b, by simpa using hn⟩
  invFun s := match s with
    | ⟨Sum.inl b, _⟩ => b
    | ⟨Sum.inr _, h⟩ => absurd hn (by simpa using h)
  left_inv _ := rfl
  right_inv s := by
    match s with
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => exact absurd hn (by simpa using h)

/-- The reference multiset of an interior production at level `n` is `interiorMultAt n p`. -/
@[simp]
theorem mult_interiorProd {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ) :
    (CountableSkeleton.oneCounter O).mult (n, φ) (O.interiorProd hn p) = O.interiorMultAt n p :=
  rfl

/-- **The references of an interior production**: at level `n ≥ n_∂`, `p` references `(m, ψ)`
exactly `c_p(m − n, ψ)` times. -/
theorem mult_interiorProd_apply {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ)
    (S : ℕ × Φ) :
    (CountableSkeleton.oneCounter O).mult (n, φ) (O.interiorProd hn p) S =
      O.interiorMult φ p ((S.1 : ℤ) - n, S.2) :=
  rfl

/-- Every reference of an interior production at level `n ≥ n_∂` lands at a level `n + j ≥ 0`. -/
theorem toNat_add_shift {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} {p : O.InteriorProduction φ}
    {y : ℤ × Φ} (hy : O.interiorMult φ p y ≠ 0) : (((n : ℤ) + y.1).toNat : ℤ) = n + y.1 := by
  have := O.neg_nBd_le_shift φ p y hy
  exact Int.toNat_of_nonneg (by omega)

/-- **A series over the references of an interior production** at level `n ≥ n_∂` reads the
reference multiset at relative levels: `Σ_S c(S)·x(S) = Σ_{(j,ψ)} c_p(j, ψ)·x(n + j, ψ)`. -/
theorem sum_interiorMultAt {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ)
    (x : ℕ × Φ → ℝ≥0∞) :
    ∑ S ∈ (O.interiorMultAt n p).support, (O.interiorMultAt n p S : ℝ≥0∞) * x S =
      ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2) := by
  rw [interiorMultAt, Finsupp.comapDomain_support]
  refine (Finset.sum_congr rfl fun S _ => ?_).trans (Finset.sum_preimage (relPos n) _ _
    (fun y => (O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2)) ?_)
  · simp [relPos]
  · intro y hy hr
    exfalso
    apply hr
    refine ⟨(((n : ℤ) + y.1).toNat, y.2), ?_⟩
    have := O.toNat_add_shift hn (Finsupp.mem_support_iff.mp hy)
    simp only [relPos, this, add_sub_cancel_left]

/-! ### Rows read at the interior levels, homogeneity, shapes -/

/-- **The interior row** of a row function `f` (a charge, a profile or a law's rows) at index `φ`:
`f` read on the interior productions of the lowest interior level `n_∂`. -/
def interiorRow {α : Type*} (f : ∀ R, (CountableSkeleton.oneCounter O).Production R → α)
    (φ : Φ) (p : O.InteriorProduction φ) : α :=
  f (O.nBd, φ) (O.interiorProd le_rfl p)

/-- A row function is **level-homogeneous** when it reads the same row at every interior level. -/
def IsLevelHomogeneous {α : Type*} (f : ∀ R, (CountableSkeleton.oneCounter O).Production R → α) :
    Prop :=
  ∀ n (hn : O.nBd ≤ n) (φ : Φ) (p : O.InteriorProduction φ),
    f (n, φ) (O.interiorProd hn p) = O.interiorRow f φ p

/-- A charge and a profile are **share-homogeneous** when both are the same at every interior
level. -/
def IsShareHomogeneous (γ : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0)
    (sp : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) : Prop :=
  O.IsLevelHomogeneous γ ∧ O.IsLevelHomogeneous sp

/-- A law is **law-homogeneous** when its rows are the same at every interior level. -/
def IsLawHomogeneous (Q : (CountableSkeleton.oneCounter O).ProperLaw) : Prop :=
  O.IsLevelHomogeneous Q.rows

/-- The pattern is **single-shift** when every interior production has all its references at
one shift. -/
def IsSingleShift : Prop :=
  ∀ (φ : Φ) (p : O.InteriorProduction φ) (y y' : ℤ × Φ),
    O.interiorMult φ p y ≠ 0 → O.interiorMult φ p y' ≠ 0 → y.1 = y'.1

/-- The interior is **degenerate** when every interior production has exactly one reference. -/
def IsDegenerateInterior : Prop :=
  ∀ (φ : Φ) (p : O.InteriorProduction φ), (O.interiorMult φ p).degree = 1

section Shifts

variable [Fintype Φ]

/-- **The largest downward shift** `j_dn`: the largest `−j` over the references of the interior
productions (`0` when no reference goes down). -/
def downShift : ℕ :=
  Finset.univ.sup fun φ => Finset.univ.sup fun p : O.InteriorProduction φ =>
    (O.interiorMult φ p).support.sup fun y => (-y.1).toNat

/-- **The largest upward shift** `j_up`: the largest `j` over the references of the interior
productions (`0` when no reference goes up). -/
def upShift : ℕ :=
  Finset.univ.sup fun φ => Finset.univ.sup fun p : O.InteriorProduction φ =>
    (O.interiorMult φ p).support.sup fun y => y.1.toNat

/-- Every interior shift is at least `−j_dn`. -/
theorem neg_downShift_le {φ : Φ} {p : O.InteriorProduction φ} {y : ℤ × Φ}
    (hy : O.interiorMult φ p y ≠ 0) : -(O.downShift : ℤ) ≤ y.1 := by
  have h : (-y.1).toNat ≤ O.downShift :=
    (Finset.le_sup (f := fun y : ℤ × Φ => (-y.1).toNat) (Finsupp.mem_support_iff.mpr hy)).trans
      ((Finset.le_sup (f := fun p : O.InteriorProduction φ =>
        (O.interiorMult φ p).support.sup fun y => (-y.1).toNat) (Finset.mem_univ p)).trans
        (Finset.le_sup (f := fun φ => Finset.univ.sup fun p : O.InteriorProduction φ =>
          (O.interiorMult φ p).support.sup fun y => (-y.1).toNat) (Finset.mem_univ φ)))
  have := Int.self_le_toNat (-y.1)
  omega

/-- Every interior shift is at most `j_up`. -/
theorem le_upShift {φ : Φ} {p : O.InteriorProduction φ} {y : ℤ × Φ}
    (hy : O.interiorMult φ p y ≠ 0) : y.1 ≤ O.upShift := by
  have h : y.1.toNat ≤ O.upShift :=
    (Finset.le_sup (f := fun y : ℤ × Φ => y.1.toNat) (Finsupp.mem_support_iff.mpr hy)).trans
      ((Finset.le_sup (f := fun p : O.InteriorProduction φ =>
        (O.interiorMult φ p).support.sup fun y => y.1.toNat) (Finset.mem_univ p)).trans
        (Finset.le_sup (f := fun φ => Finset.univ.sup fun p : O.InteriorProduction φ =>
          (O.interiorMult φ p).support.sup fun y => y.1.toNat) (Finset.mem_univ φ)))
  have := Int.self_le_toNat y.1
  omega

end Shifts

/-! ### The scalar series at an index -/

/-- **The shift polynomial** `shp_p(𝔷) = Σ_{(j,ψ)} c_p(j, ψ)·𝔷^j` of an interior production: the
generating Laurent polynomial of the shifts of its references. -/
def shiftPolynomial {φ : Φ} (p : O.InteriorProduction φ) (z : ℝ) : ℝ :=
  ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * z ^ y.1

/-- **The share series** `shr(𝔷) = Σ_p sp_p/shp_p(𝔷)` of a profile at index `φ`, over the interior
productions of the index. Junk: a terminal production (`shp_p = 0`) adds `0`. -/
def shareHarmonic (sp : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ)
    (z : ℝ) : ℝ :=
  ∑ p, (O.interiorRow sp φ p).toReal / O.shiftPolynomial p z

/-- **The interior mean** `mp(𝔷) = Σ_p Q(p)·shp_p(𝔷)` of a row function `Q` at index `φ`: the
growth factor of the test function `𝔷^level` under one step of the mean matrix. An infinite entry of
the row reads `0`; a law has none. -/
def interiorMean (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ)
    (z : ℝ) : ℝ :=
  ∑ p, (O.interiorRow Q φ p).toReal * O.shiftPolynomial p z

/-- **The least interior mean** `mp_min = inf_{𝔷 ≥ 1} mp(𝔷)`, an infimum over `[1, ∞)`. -/
def interiorMeanMin (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ) :
    ℝ :=
  ⨅ z : Set.Ici (1 : ℝ), O.interiorMean Q φ z

/-- **The interior drift** `mp′(1) = Σ_p Q(p)·Σ_{(j,ψ)} c_p(j, ψ)·j`: the mean total shift of the
references of one interior step at index `φ`. An infinite entry of the row reads `0`; a law has
none. -/
def interiorDrift (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ) : ℝ :=
  ∑ p, (O.interiorRow Q φ p).toReal *
    ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * y.1

/-- At `𝔷 = 1` the shift polynomial is the number of references. -/
theorem shiftPolynomial_one {φ : Φ} (p : O.InteriorProduction φ) :
    O.shiftPolynomial p 1 = (O.interiorMult φ p).degree := by
  simp [shiftPolynomial, Finsupp.degree_apply]

/-- At `𝔷 > 0` the shift polynomial is nonnegative. -/
theorem shiftPolynomial_nonneg {φ : Φ} (p : O.InteriorProduction φ) {z : ℝ} (hz : 0 < z) :
    0 ≤ O.shiftPolynomial p z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_pos hz _).le

/-- At `𝔷 > 0` the shift polynomial of a production with a reference is positive. -/
theorem shiftPolynomial_pos {φ : Φ} {p : O.InteriorProduction φ} (hp : O.interiorMult φ p ≠ 0)
    {z : ℝ} (hz : 0 < z) : 0 < O.shiftPolynomial p z := by
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hp
  refine Finset.sum_pos' (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_pos hz _).le)
    ⟨y, hy, mul_pos ?_ (zpow_pos hz _)⟩
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy))

theorem hasDerivAt_shiftPolynomial {φ : Φ} (p : O.InteriorProduction φ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (O.shiftPolynomial p)
      (∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * ((y.1 : ℝ) * z ^ (y.1 - 1))) z := by
  unfold shiftPolynomial
  have := HasDerivAt.fun_sum (u := (O.interiorMult φ p).support) (x := z)
    (A := fun y z => (O.interiorMult φ p y : ℝ) * z ^ y.1)
    (fun y _ => (hasDerivAt_zpow y.1 z (Or.inl hz)).const_mul _)
  simpa using this

theorem continuousOn_shiftPolynomial {φ : Φ} (p : O.InteriorProduction φ) :
    ContinuousOn (O.shiftPolynomial p) (Set.Ioi 0) := fun _ hz =>
  (O.hasDerivAt_shiftPolynomial p (ne_of_gt hz)).continuousAt.continuousWithinAt

/-- **The interior mean is continuous** on `𝔷 > 0`. -/
theorem continuousOn_interiorMean
    (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ) :
    ContinuousOn (O.interiorMean Q φ) (Set.Ioi 0) := by
  unfold interiorMean
  exact continuousOn_finsetSum _ fun p _ =>
    continuousOn_const.mul (O.continuousOn_shiftPolynomial p)

/-- **The share series is continuous** on `𝔷 > 0` when no interior production of the index is
terminal. -/
theorem continuousOn_shareHarmonic
    (sp : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) {φ : Φ}
    (hφ : ∀ p : O.InteriorProduction φ, O.interiorMult φ p ≠ 0) :
    ContinuousOn (O.shareHarmonic sp φ) (Set.Ioi 0) := by
  unfold shareHarmonic
  exact continuousOn_finsetSum _ fun p _ => continuousOn_const.div
    (O.continuousOn_shiftPolynomial p) fun _ hz => (O.shiftPolynomial_pos (hφ p) hz).ne'

/-- **The derivative of the interior mean at `𝔷 = 1` is the interior drift.** -/
theorem hasDerivAt_interiorMean_one
    (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) (φ : Φ) :
    HasDerivAt (O.interiorMean Q φ) (O.interiorDrift Q φ) 1 := by
  unfold interiorMean interiorDrift
  have := HasDerivAt.fun_sum (u := Finset.univ) (x := 1)
    (A := fun p z => (O.interiorRow Q φ p).toReal * O.shiftPolynomial p z)
    (fun p _ => (O.hasDerivAt_shiftPolynomial p one_ne_zero).const_mul _)
  simpa using this

/-- At `𝔷 > 0` the interior mean is nonnegative. -/
theorem interiorMean_nonneg (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞)
    (φ : Φ) {z : ℝ} (hz : 0 < z) : 0 ≤ O.interiorMean Q φ z :=
  Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (O.shiftPolynomial_nonneg p hz)

/-- `mp_min ≤ mp(𝔷)` at every `𝔷 ≥ 1`. -/
theorem interiorMeanMin_le (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞)
    (φ : Φ) {z : ℝ} (hz : 1 ≤ z) : O.interiorMeanMin Q φ ≤ O.interiorMean Q φ z :=
  ciInf_le ⟨0, by
    rintro _ ⟨w, rfl⟩
    exact O.interiorMean_nonneg Q φ (zero_lt_one.trans_le w.2)⟩ (⟨z, hz⟩ : Set.Ici (1 : ℝ))

/-- `mp_min` is at least every lower bound of `mp` on `[1, ∞)`. -/
theorem le_interiorMeanMin (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞)
    (φ : Φ) {c : ℝ} (hc : ∀ z, 1 ≤ z → c ≤ O.interiorMean Q φ z) : c ≤ O.interiorMeanMin Q φ :=
  le_ciInf fun z => hc z z.2

/-- **The infimum `mp_min` is attained** on `[1, ∞)` when some interior production of positive
mass has a reference at a positive shift. -/
theorem exists_interiorMean_eq_interiorMeanMin
    (Q : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) {φ : Φ}
    (hup : ∃ (p : O.InteriorProduction φ) (y : ℤ × Φ), 0 < (O.interiorRow Q φ p).toReal ∧
      O.interiorMult φ p y ≠ 0 ∧ 0 < y.1) :
    ∃ z, 1 ≤ z ∧ O.interiorMean Q φ z = O.interiorMeanMin Q φ := by
  obtain ⟨p, y, hq, hy, hj⟩ := hup
  set q := (O.interiorRow Q φ p).toReal
  -- `mp(𝔷) ≥ q·𝔷` on `[1, ∞)`
  have hlow : ∀ z, 1 ≤ z → q * z ≤ O.interiorMean Q φ z := by
    intro z hz
    have hz0 : 0 < z := zero_lt_one.trans_le hz
    have h1 : z ≤ (O.interiorMult φ p y : ℝ) * z ^ y.1 := by
      have hc : (1 : ℝ) ≤ O.interiorMult φ p y := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
      have hzj : z ≤ z ^ y.1 := by
        calc z = z ^ (1 : ℤ) := (zpow_one z).symm
          _ ≤ z ^ y.1 := zpow_le_zpow_right₀ hz (by omega)
      nlinarith [zpow_pos hz0 y.1]
    have h2 : (O.interiorMult φ p y : ℝ) * z ^ y.1 ≤ O.shiftPolynomial p z :=
      Finset.single_le_sum (f := fun y => (O.interiorMult φ p y : ℝ) * z ^ y.1)
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_pos hz0 _).le)
        (Finsupp.mem_support_iff.mpr hy)
    have h3 : q * O.shiftPolynomial p z ≤ O.interiorMean Q φ z :=
      Finset.single_le_sum (f := fun p => (O.interiorRow Q φ p).toReal * O.shiftPolynomial p z)
        (fun p _ => mul_nonneg ENNReal.toReal_nonneg (O.shiftPolynomial_nonneg p hz0))
        (Finset.mem_univ p)
    nlinarith
  -- the minimum over the compact `[1, Z]`, with `Z` beyond which `mp > mp(1)`
  set Z := max 1 (O.interiorMean Q φ 1 / q + 1)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hcont : ContinuousOn (O.interiorMean Q φ) (Set.Icc 1 Z) :=
    (O.continuousOn_interiorMean Q φ).mono fun z hz => zero_lt_one.trans_le hz.1
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hZ) hcont
  refine ⟨z₀, hz₀.1, le_antisymm (le_interiorMeanMin O Q φ fun z hz => ?_) (O.interiorMeanMin_le
    Q φ hz₀.1)⟩
  by_cases hzZ : z ≤ Z
  · exact hmin ⟨hz, hzZ⟩
  · refine (hmin ⟨le_rfl, hZ⟩).trans ?_
    refine le_trans ?_ (hlow z hz)
    have : O.interiorMean Q φ 1 / q + 1 < z := lt_of_le_of_lt (le_max_right _ _) (not_le.mp hzZ)
    have := (div_lt_iff₀ hq).mp (by linarith : O.interiorMean Q φ 1 / q < z)
    linarith

/-! ### The one-rule projection -/

/-- **The one-rule projection**: the skeleton on the indices whose rule `φ` has the interior list
at index `φ`, every reference `⟨R_{n+j}⟩` at index `ψ` read as the rule `ψ` (the levels
forgotten). Its charge and profile are the interior rows `interiorRow γ`, `interiorRow sp`. -/
def oneRuleProjection : CountableSkeleton Φ where
  Production φ := O.InteriorProduction φ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult φ p := (O.interiorMult φ p).mapDomain Prod.snd

end OneCounterPattern

end PricedGrammars

end
