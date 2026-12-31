/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Potential
public import PricedGrammars.Countable.LawFamily
public import PricedGrammars.Countable.Moments

/-!
# The expected charge of a law on a countable skeleton

For a row function `Q` (the rows of a law, or a pricing output) and a charge `γ`, the mean matrix
`M_Q` and the charge per node `d^γ_Q` are `CountableSkeleton.meanMatrix` and
`CountableSkeleton.chargePerNode`. The *expected charge* of `Q` is the potential
`Γ̄^γ_Q = Σ_{k ≥ 0} M_Q^k d^γ_Q ∈ [0, ∞]^V`, a series taken in `[0, ∞]` with no convergence
hypothesis (it may be `⊤` at a rule); the *expected size* is the potential of the constant function
`1`. At a share scale `𝔰` the *discounted expected charge* is
`Γ̄^{γ,𝔰}_Q = Σ_{k ≥ 0} 𝔰^{-(k+1)} M_Q^k d^γ_Q`. This module defines them with the production charge
at the expected charge, finite expected charge, the set of strictly positive laws of finite expected
charge, finite expected size, the safe laws on countable skeletons and the Park certificates of
finite expected charge, and characterises the irreducibility of the mean matrix.

## Main definitions

* `CountableSkeleton.ProperLaw.rows` — the rows of a law as a row function.
* `CountableSkeleton.expectedCharge` — the expected charge `Γ̄^γ_Q` of a row function.
* `CountableSkeleton.prodChargeAtExpected` — the expected charge `Γ̄^γ_Q(p)` through a
  production.
* `CountableSkeleton.HasFiniteExpectedCharge` — `Γ̄^γ_Q` finite at every rule.
* `CountableSkeleton.lawsOfFiniteExpectedCharge` — the strictly positive laws of finite expected
  charge.
* `CountableSkeleton.expectedSize`, `CountableSkeleton.HasFiniteExpectedSize` — the expected size
  and its finiteness at every rule.
* `CountableSkeleton.IsSafeLaw` — a strictly positive law of finite expected size from every rule.
* `CountableSkeleton.discountedExpectedCharge`, `CountableSkeleton.prodChargeAtDiscounted`
  — the discounted expected charge `Γ̄^{γ,𝔰}_Q` and its value through a production.
* `CountableSkeleton.IsParkCertificate` — a vector `y`, finite and positive at every rule, with
  `d^γ_Q + M_Q y ≤ y`.

## Main results

* `CountableSkeleton.expectedCharge_eq` — `Γ̄^γ_Q = d^γ_Q + M_Q Γ̄^γ_Q`; no hypothesis.
* `CountableSkeleton.isLeast_expectedCharge`, `CountableSkeleton.expectedCharge_le_of_le`,
  `CountableSkeleton.IsParkCertificate.expectedCharge_le` — `Γ̄^γ_Q` is the least solution of
  `y = d^γ_Q + M_Q y` in `[0, ∞]^V`, lies below every `y` with `d^γ_Q + M_Q y ≤ y`, and so below
  every Park certificate; no hypothesis.
* `CountableSkeleton.isParkCertificate_expectedCharge` — `Γ̄^γ_Q` is a Park certificate when it
  is finite and positive at every rule;
  `CountableSkeleton.isParkCertificate_expectedCharge_rows` — in particular for a law of finite
  expected charge at a charge positive on every production.
* `CountableSkeleton.isLeast_discountedExpectedCharge`,
  `CountableSkeleton.isLeast_discountedExpectedCharge_of_le` — for `𝔰 ∈ (0, ∞)`, `Γ̄^{γ,𝔰}_Q` is the
  least `y` in `[0, ∞]^V` with `d^γ_Q + M_Q y = 𝔰y`, and with `d^γ_Q + M_Q y ≤ 𝔰y`;
  `CountableSkeleton.discountedExpectedCharge_one` — at `𝔰 = 1` it is `Γ̄^γ_Q`.
* `CountableSkeleton.expectedCharge_unitCharge` — for a law, the expected charge at the unit
  charge is the expected size.
* `CountableSkeleton.chargePerNode_pos`, `CountableSkeleton.expectedCharge_pos` — for a law
  and a charge positive on every production, the charge per node and the expected charge are
  positive.
* `CountableSkeleton.reach_of_isIrreducible` — at a strictly positive law with irreducible mean
  matrix every rule reaches every rule.
* `CountableSkeleton.meanMatrix_ne_zero_iff`, `CountableSkeleton.isIrreducible_meanMatrix_iff` —
  `M_Q(R,S) ≠ 0` iff some production of positive probability references `S`; for a strictly
  positive law, the mean matrix is irreducible iff every rule reaches every rule along a nonempty
  chain of references.

## Modeling decisions

* **One definition on a row function.** The expected charge, the expected size and the Park
  certificates read a row function, so that a law's (at `ProperLaw.rows`) and a pricing
  output's (at `CountableSkeleton.pricingOutput`) are the same definitions.
* **The potential of `NonnegKernel`.** `Γ̄^γ_Q` is `NonnegKernel.potential` of the mean matrix at
  the charge per node: a series in `[0, ∞]`, defined with no spectral or convergence hypothesis;
  "the least solution of `y = d + M y`" is the minimal-solution theorem of that kernel.
* **The discounted expected charge** is the potential of the scaled kernel `𝔰⁻¹ M_Q` at the
  scaled charge per node `𝔰⁻¹ d^γ_Q`, defined at every `𝔰 ∈ [0, ∞]` (at `𝔰 = 0` every nonzero term
  is `⊤`, at `𝔰 = ⊤` it is `0`); its statements carry `𝔰 ≠ 0` and `𝔰 ≠ ⊤`.
* **A Park certificate is finite and positive.** A certificate with an infinite entry certifies
  nothing (`y ≡ ⊤` satisfies the inequality), so the predicate carries `0 < y < ⊤` at every rule;
  the comparison `Γ̄^γ_Q ≤ y` holds for every supersolution (`expectedCharge_le_of_le`).
* **Finiteness as predicates.** Finite expected charge and finite expected size are predicates on
  the row function; strict positivity of a law is `CountableSkeleton.IsPositiveLaw`.
* **The tree-law visitation** `Gr_Q(R,S) = Σ_n M_Q^n(R,S)` is `NonnegKernel.green` of the mean
  matrix, with no separate name.

## Scope

Nothing here proves that the expected charge or the expected size is finite, relates the
expected size to a spectral radius, or relates the expected charge to derivations. The rates,
the first-return mass, the Vere-Jones classes, local survival and the generation sizes are not
defined. Irreducibility is stated as a chain of references; its form through the powers of the
kernel is not proved here.

## Tags

countable skeleton, law, expected charge, potential, expected size, safe law, Park certificate,
irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The **rows of a law** as a row function: `Q.rows R p = Q(p|R)`. -/
def ProperLaw.rows (Q : G.ProperLaw) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q.productionLaw R p

@[simp]
theorem ProperLaw.rows_apply (Q : G.ProperLaw) (R : V) (p : G.Production R) :
    Q.rows R p = Q.productionLaw R p := rfl

/-- The rows of a law sum to one at every rule. -/
theorem ProperLaw.tsum_rows (Q : G.ProperLaw) (R : V) : ∑' p, Q.rows R p = 1 :=
  PMF.tsum_coe _

/-- The rows of a law are finite. -/
theorem ProperLaw.rows_ne_top (Q : G.ProperLaw) (R : V) (p : G.Production R) : Q.rows R p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)

/-- The rows of the law priced at a solved charge are the pricing output. -/
@[simp]
theorem IsSolvedCharge.pricedLaw_rows {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) :
    h.pricedLaw.rows = G.pricingOutput γ m x := rfl

variable (G)

/-! ### The expected charge -/

/-- **The expected charge** `Γ̄^γ_Q = Σ_{k ≥ 0} M_Q^k d^γ_Q` of a row function `Q` at a charge `γ`:
the potential of the charge per node under the mean matrix, in `[0, ∞]^V`. For a law it is the
expected charge of a derivation; it may be `⊤` at a rule. -/
def expectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    V → ℝ≥0∞ :=
  (G.meanMatrix Q).potential (G.chargePerNode γ Q)

/-- **The production charge at the expected charge** `Γ̄^γ_Q(p) = γ(p) + Σ_S c_p(S)·Γ̄^γ_Q(S)`. -/
def prodChargeAtExpected (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) (p : G.Production R) : ℝ≥0∞ :=
  G.prodCharge γ (G.expectedCharge γ Q) p

/-- A row function is **of finite expected charge** when `Γ̄^γ_Q` is finite at every rule. -/
def HasFiniteExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    Prop :=
  ∀ R, G.expectedCharge γ Q R ≠ ⊤

/-- **The laws of finite expected charge** `Lfc_γ`: the strictly positive laws whose expected
`γ`-charge is finite at every rule. -/
def lawsOfFiniteExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) : Set G.ProperLaw :=
  {Q | IsPositiveLaw Q ∧ G.HasFiniteExpectedCharge γ Q.rows}

/-- **The expected size** `Σ_{k ≥ 0} M_Q^k 𝟙` of a row function: for a law, the expected number of
nodes of a derivation from each rule; it may be `⊤`. -/
def expectedSize (Q : ∀ R, G.Production R → ℝ≥0∞) : V → ℝ≥0∞ :=
  (G.meanMatrix Q).potential 1

/-- **Finite expected size** (FS): the expected size is finite at every rule. -/
def HasFiniteExpectedSize (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∀ R, G.expectedSize Q R ≠ ⊤

/-- A **safe law** on countable skeletons: a law (proper by type) that is strictly positive and of
finite expected size from every rule. -/
def IsSafeLaw (Q : G.ProperLaw) : Prop :=
  IsPositiveLaw Q ∧ G.HasFiniteExpectedSize Q.rows

/-- **The discounted expected charge** `Γ̄^{γ,𝔰}_Q = Σ_{k ≥ 0} 𝔰^{-(k+1)} M_Q^k d^γ_Q` of a row
function at a charge `γ` and a share scale `𝔰`: the potential of the charge per node scaled by `𝔰⁻¹`
under the mean matrix scaled by `𝔰⁻¹`, in `[0, ∞]^V`. It is the least `y` with `d^γ_Q + M_Q y = 𝔰y`
for `𝔰 ∈ (0, ∞)` (`isLeast_discountedExpectedCharge`). At `𝔰 = 0` every nonzero term of the series
is `⊤`; at `𝔰 = ⊤` every term is `0`. -/
def discountedExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (s : ℝ≥0∞) : V → ℝ≥0∞ :=
  (s⁻¹ • G.meanMatrix Q).potential (s⁻¹ • G.chargePerNode γ Q)

/-- **The production charge at the discounted expected charge**
`Γ̄^{γ,𝔰}_Q(p) = γ(p) + Σ_S c_p(S)·Γ̄^{γ,𝔰}_Q(S)`. -/
def prodChargeAtDiscounted (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  G.prodCharge γ (G.discountedExpectedCharge γ Q s) p

/-- A **Park certificate of finite expected charge** for a row function `Q` at a charge `γ`: a
vector `y`, finite and positive at every rule, with `d^γ_Q + M_Q y ≤ y` at every rule. -/
structure IsParkCertificate (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop where
  /-- Positive at every rule. -/
  pos : ∀ R, 0 < y R
  /-- Finite at every rule. -/
  ne_top : ∀ R, y R ≠ ⊤
  /-- The supersolution inequality `d^γ_Q + M_Q y ≤ y`. -/
  le : G.chargePerNode γ Q + G.meanMatrix Q • y ≤ y

variable {G}

/-! ### Unfolding and the minimal-solution property -/

theorem expectedCharge_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.expectedCharge γ Q R = ∑' n, (G.meanMatrix Q ^ n • G.chargePerNode γ Q) R := rfl

theorem prodChargeAtExpected_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.prodChargeAtExpected γ Q R p = G.prodCharge γ (G.expectedCharge γ Q) p := rfl

theorem expectedSize_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.expectedSize Q R = ∑' n, (G.meanMatrix Q ^ n • (1 : V → ℝ≥0∞)) R := rfl

/-- **The expected charge solves its system**: `Γ̄^γ_Q = d^γ_Q + M_Q Γ̄^γ_Q`. -/
theorem expectedCharge_eq (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.expectedCharge γ Q = G.chargePerNode γ Q + G.meanMatrix Q • G.expectedCharge γ Q :=
  NonnegKernel.potential_eq _ _

/-- **The expected charge is the least solution** of `y = d^γ_Q + M_Q y` in `[0, ∞]^V`. -/
theorem isLeast_expectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) :
    IsLeast {y | y = G.chargePerNode γ Q + G.meanMatrix Q • y} (G.expectedCharge γ Q) :=
  NonnegKernel.isLeast_potential_of_eq _ _

/-- **The expected charge lies below every supersolution** `d^γ_Q + M_Q y ≤ y` in `[0, ∞]^V`. -/
theorem expectedCharge_le_of_le {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞}
    (hy : G.chargePerNode γ Q + G.meanMatrix Q • y ≤ y) : G.expectedCharge γ Q ≤ y :=
  NonnegKernel.potential_le_of_le _ hy

/-- **The expected charge lies below every Park certificate.** -/
theorem IsParkCertificate.expectedCharge_le {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsParkCertificate γ Q y) :
    G.expectedCharge γ Q ≤ y :=
  expectedCharge_le_of_le hy.le

/-- **The expected charge is a Park certificate** where it is finite and positive at every
rule. -/
theorem isParkCertificate_expectedCharge {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hfin : G.HasFiniteExpectedCharge γ Q)
    (hpos : ∀ R, 0 < G.expectedCharge γ Q R) :
    G.IsParkCertificate γ Q (G.expectedCharge γ Q) :=
  ⟨hpos, hfin, (expectedCharge_eq γ Q).symm.le⟩

/-! ### The discounted expected charge -/

theorem discountedExpectedCharge_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) :
    G.discountedExpectedCharge γ Q s R =
      ∑' n, s⁻¹ ^ (n + 1) * (G.meanMatrix Q ^ n • G.chargePerNode γ Q) R :=
  congrFun (NonnegKernel.potential_smul_smul _ _ _) R

/-- **The discounted expected charge is the least solution** of `d^γ_Q + M_Q y = 𝔰y` in
`[0, ∞]^V`, for `𝔰 ∈ (0, ∞)`. -/
theorem isLeast_discountedExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    IsLeast {y | G.chargePerNode γ Q + G.meanMatrix Q • y = s • y}
      (G.discountedExpectedCharge γ Q s) := by
  rw [show G.discountedExpectedCharge γ Q s = _ from NonnegKernel.potential_smul_smul _ _ _]
  exact NonnegKernel.isLeast_potential_discounted_of_eq _ hs0 hs _

/-- **The discounted expected charge is the least supersolution** of `d^γ_Q + M_Q y ≤ 𝔰y` in
`[0, ∞]^V`, for `𝔰 ∈ (0, ∞)`. -/
theorem isLeast_discountedExpectedCharge_of_le (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    IsLeast {y | G.chargePerNode γ Q + G.meanMatrix Q • y ≤ s • y}
      (G.discountedExpectedCharge γ Q s) := by
  rw [show G.discountedExpectedCharge γ Q s = _ from NonnegKernel.potential_smul_smul _ _ _]
  exact NonnegKernel.isLeast_potential_discounted _ hs0 hs _

/-- **At share scale one the discounted expected charge is the expected charge.** -/
theorem discountedExpectedCharge_one (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.discountedExpectedCharge γ Q 1 = G.expectedCharge γ Q := by
  rw [discountedExpectedCharge, inv_one, one_smul, one_smul, expectedCharge]

theorem prodChargeAtDiscounted_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) (p : G.Production R) :
    G.prodChargeAtDiscounted γ Q s R p =
      G.prodCharge γ (G.discountedExpectedCharge γ Q s) p := rfl

/-! ### Laws: the charge per node, the unit charge and positivity -/

/-- **For a law, the charge per node at the unit charge is one** at every rule. -/
theorem chargePerNode_unitCharge (Q : G.ProperLaw) :
    G.chargePerNode G.unitCharge Q.rows = 1 := by
  funext R
  simp only [chargePerNode_apply, unitCharge, ENNReal.coe_one, mul_one, Pi.one_apply]
  exact Q.tsum_rows R

/-- **For a law, the expected charge at the unit charge is the expected size.** -/
theorem expectedCharge_unitCharge (Q : G.ProperLaw) :
    G.expectedCharge G.unitCharge Q.rows = G.expectedSize Q.rows := by
  rw [expectedCharge, chargePerNode_unitCharge, expectedSize]

/-- **For a law and a charge positive on every production, the charge per node is positive** at
every rule. -/
theorem chargePerNode_pos {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) (R : V) : 0 < G.chargePerNode γ Q.rows R := by
  obtain ⟨p, hp⟩ := (Q.productionLaw R).support_nonempty
  rw [PMF.mem_support_iff, ← ProperLaw.rows_apply] at hp
  rw [chargePerNode_apply]
  exact (ENNReal.mul_pos hp (ENNReal.coe_pos.mpr (hγ R p)).ne').trans_le
    (ENNReal.le_tsum (f := fun p => Q.rows R p * γ R p) p)

/-- **For a law and a charge positive on every production, the expected charge is positive** at
every rule. -/
theorem expectedCharge_pos {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) (R : V) : 0 < G.expectedCharge γ Q.rows R := by
  rw [expectedCharge_eq]
  exact (chargePerNode_pos hγ Q R).trans_le le_self_add

/-- **For a law of finite expected charge at a charge positive on every production, the expected
charge is a Park certificate.** -/
theorem isParkCertificate_expectedCharge_rows {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hfin : G.HasFiniteExpectedCharge γ Q.rows) :
    G.IsParkCertificate γ Q.rows (G.expectedCharge γ Q.rows) :=
  isParkCertificate_expectedCharge hfin (expectedCharge_pos hγ Q)

/-! ### The support of the mean matrix and irreducibility -/

/-- An entry of the mean matrix is nonzero exactly when some production of nonzero row value
references the column rule. -/
theorem meanMatrix_ne_zero_iff (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    G.meanMatrix Q R S ≠ 0 ↔ ∃ p, Q R p ≠ 0 ∧ G.mult R p S ≠ 0 := by
  simp [meanMatrix_apply, ENNReal.tsum_eq_zero, not_or]

/-- For a strictly positive law, an entry of the mean matrix is nonzero exactly when the row rule
references the column rule. -/
theorem meanMatrix_ne_zero_iff_refs {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (R S : V) :
    G.meanMatrix Q.rows R S ≠ 0 ↔ G.Refs R S := by
  rw [meanMatrix_ne_zero_iff]
  exact ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, (hQ R p).ne', hp⟩⟩

/-- With a strictly positive law whose mean matrix is irreducible, every rule reaches every rule. -/
theorem reach_of_isIrreducible {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R S : V) : G.Reach R S :=
  (Relation.TransGen.mono (fun a b h => (meanMatrix_ne_zero_iff_refs hQ a b).1 h) R S
    (hirr R S)).to_reflTransGen

/-- **For a strictly positive law the mean matrix is irreducible** exactly when every rule reaches
every rule along a nonempty chain of references. -/
theorem isIrreducible_meanMatrix_iff {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    (G.meanMatrix Q.rows).IsIrreducible ↔ ∀ R S, Relation.TransGen G.Refs R S := by
  have h : (fun a b => G.meanMatrix Q.rows a b ≠ 0) = G.Refs := by
    funext a b
    exact propext (meanMatrix_ne_zero_iff_refs hQ a b)
  rw [NonnegKernel.IsIrreducible, h]

end CountableSkeleton

end PricedGrammars

end
