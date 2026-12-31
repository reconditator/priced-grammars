/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Encodable -- shake: keep (instance)
public import PricedGrammars.Countable.CountVectorLaw
public import PricedGrammars.Countable.Lumping

/-!
# The quotient law of a lumpable law

Let `π : V → W` send each rule of a countable skeleton `G` to its class, and `Q` a law. At a rule
`R`, the *class-count law* is the law of the vector of class counts `(c_p ∘ π⁻¹)` of the references
of the production drawn from `Q(·|R)`: the image of the count-vector law of the row under
`Finsupp.mapDomain π`. The *lumped row* at a class `a` is the class-count law at a chosen rule of
`a` (the choice of `CountableSkeleton.lumpedMeanMatrix`; the point mass at the empty count vector
at a class with no rule). The *lumped skeleton* has the classes as rules and, at a class `a`, one
production for each count vector of positive lumped mass, whose reference multiset is that count
vector; the *lumped law* gives it its lumped mass. For a lumpable `Q`
(`CountableSkeleton.IsLumpable`) the lumped row at `π R` is the class-count law at `R`, and the
lumped law is a lumping of `Q` along `π` in the sense of `CountableSkeleton.IsLumpingOf`; so every
transfer proved for a lumping (the tree system, the finishing probabilities, the mean matrix, the
rates, the expected size, the conditioned rows) reads `Q` through this quotient law. Its mean matrix
is `M_𝔓` (`CountableSkeleton.lumpedMeanMatrix`) for every law.

## Main definitions

* `CountableSkeleton.ProperLaw.classCountLaw` — the class-count law at a rule.
* `CountableSkeleton.ProperLaw.lumpedRow` — the class-count law at a chosen rule of a class.
* `CountableSkeleton.ProperLaw.lumpedSkeleton` — the skeleton of the classes.
* `CountableSkeleton.ProperLaw.lumpedLaw` — the quotient law on it.

## Main results

* `CountableSkeleton.ProperLaw.classCountLaw_apply_eq_tsum_countVectorLaw` — the class-count law
  is the image of the count-vector law under `Finsupp.mapDomain π`;
  `CountableSkeleton.ProperLaw.classCountLaw_id` — at `π = id` it is the count-vector law.
* `CountableSkeleton.ProperLaw.isLumpable_iff_classCountLaw_eq` — `Q` is lumpable iff its
  class-count laws agree within each class.
* `CountableSkeleton.ProperLaw.lumpedRow_eq_classCountLaw` — for a lumpable law the lumped row at
  `π R` is the class-count law at `R`.
* `CountableSkeleton.ProperLaw.isLumpingOf_lumpedLaw` — a lumpable law lumps onto its quotient
  law along `π`.
* `CountableSkeleton.ProperLaw.isPositiveLaw_lumpedLaw` — the quotient law is strictly positive.
* `CountableSkeleton.ProperLaw.meanMatrix_lumpedLaw` — its mean matrix is `M_𝔓`; no lumpability.
* `CountableSkeleton.lumpedRow_surjInv` — for a surjective `π` the lumped row of a class is the
  class-count law at the chosen rule of the class.

## Modeling decisions

* **A partition is a map** `π : V → W`, as for `CountableSkeleton.IsLumpable`; the lumped
  skeleton needs `[Countable W]` (its productions are count vectors, a countable set). Finiteness
  of `W` and surjectivity of `π` are hypotheses of the statements that use them.
* **The productions are the count vectors of positive mass**, so the quotient law is strictly
  positive; a class with no rule gets a single terminal production (the empty count vector) of mass
  one, a junk row no rule of `G` reads.
* **Read, not formed.** The quotient law is read from `Q` and `π`; nothing prices or installs it.

## Scope

* Nothing here proves the finite-type theorems at the quotient; they are read through the
  transfers of `CountableSkeleton.IsLumpingOf` at this law.

## Tags

countable skeleton, lumpable, quotient law, class counts, count-vector law, multitype branching
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

open Classical in
/-- The class-count masses of a law at a rule total one. -/
theorem ProperLaw.tsum_classCountMass (Q : G.ProperLaw) (π : V → W) (R : V) :
    ∑' c : W →₀ ℕ, (∑' p, if (G.mult R p).mapDomain π = c then Q.rows R p else 0) = 1 := by
  have h := ENNReal.tsum_mul_comp_eq_tsum_fiber (Q.rows R) (fun p => (G.mult R p).mapDomain π)
    fun _ => 1
  simp only [mul_one] at h
  rw [← h, Q.tsum_rows]

open Classical in
/-- **The class-count law** at a rule `R`: the law of the vector of class counts of the references
of the production drawn from `Q(·|R)`. -/
def ProperLaw.classCountLaw (Q : G.ProperLaw) (π : V → W) (R : V) : PMF (W →₀ ℕ) :=
  ⟨fun c => ∑' p, if (G.mult R p).mapDomain π = c then Q.rows R p else 0,
    ENNReal.summable.hasSum_iff.mpr (Q.tsum_classCountMass π R)⟩

open Classical in
theorem ProperLaw.classCountLaw_apply (Q : G.ProperLaw) (π : V → W) (R : V) (c : W →₀ ℕ) :
    Q.classCountLaw π R c = ∑' p, if (G.mult R p).mapDomain π = c then Q.rows R p else 0 := rfl

open Classical in
/-- **The class-count law is the image of the count-vector law** under `Finsupp.mapDomain π`. -/
theorem ProperLaw.classCountLaw_apply_eq_tsum_countVectorLaw (Q : G.ProperLaw) (π : V → W)
    (R : V) (c : W →₀ ℕ) :
    Q.classCountLaw π R c =
      ∑' n : V →₀ ℕ, if n.mapDomain π = c then G.countVectorLaw Q.rows R n else 0 := by
  have h := tsum_countVectorLaw_mul Q.rows R fun n => if n.mapDomain π = c then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, classCountLaw_apply]

/-- **At the identity partition the class-count law is the count-vector law.** -/
theorem ProperLaw.classCountLaw_id (Q : G.ProperLaw) (R : V) (n : V →₀ ℕ) :
    Q.classCountLaw id R n = G.countVectorLaw Q.rows R n := by
  classical
  rw [classCountLaw_apply_eq_tsum_countVectorLaw]
  simp only [Finsupp.mapDomain_id]
  exact (tsum_eq_single n fun m hm => if_neg hm).trans (if_pos rfl)

/-- **A law is lumpable iff its class-count laws agree within each class.** -/
theorem ProperLaw.isLumpable_iff_classCountLaw_eq (Q : G.ProperLaw) (π : V → W) :
    G.IsLumpable Q.rows π ↔ ∀ R R', π R = π R' → Q.classCountLaw π R = Q.classCountLaw π R' := by
  classical
  constructor
  · intro h R R' hRR'
    ext c
    rw [classCountLaw_apply, classCountLaw_apply]
    convert h R R' hRR' c
  · intro h R R' hRR' c
    have := congrArg (fun μ : PMF (W →₀ ℕ) => μ c) (h R R' hRR')
    simp only [classCountLaw_apply] at this
    convert this

open Classical in
/-- **The lumped row** at a class `a`: the class-count law at a chosen rule of `a`, and the point
mass at the empty count vector at a class with no rule. -/
def ProperLaw.lumpedRow (Q : G.ProperLaw) (π : V → W) (a : W) : PMF (W →₀ ℕ) :=
  if h : ∃ R, π R = a then Q.classCountLaw π h.choose else PMF.pure 0

/-- **For a lumpable law the lumped row at the class of `R` is the class-count law at `R`.** -/
theorem ProperLaw.lumpedRow_eq_classCountLaw {Q : G.ProperLaw} {π : V → W}
    (h : G.IsLumpable Q.rows π) (R : V) : Q.lumpedRow π (π R) = Q.classCountLaw π R := by
  have hex : ∃ R', π R' = π R := ⟨R, rfl⟩
  rw [lumpedRow, dif_pos hex]
  exact (Q.isLumpable_iff_classCountLaw_eq π).1 h _ _ hex.choose_spec

variable [Countable W]

/-- **The lumped skeleton**: the classes as rules; at a class `a`, one production for each count
vector of positive mass under the lumped row at `a`, whose reference multiset is that count
vector. -/
def ProperLaw.lumpedSkeleton (Q : G.ProperLaw) (π : V → W) : CountableSkeleton W where
  Production a := (Q.lumpedRow π a).support
  countable _ := inferInstance
  nonempty a := (Q.lumpedRow π a).support_nonempty.to_subtype
  mult _ c := c.1

/-- **The quotient law** of `Q` along `π`: on the lumped skeleton, each count vector gets its mass
under the lumped row. -/
def ProperLaw.lumpedLaw (Q : G.ProperLaw) (π : V → W) : (Q.lumpedSkeleton π).ProperLaw where
  productionLaw a := ⟨fun c => Q.lumpedRow π a c.1, ENNReal.summable.hasSum_iff.mpr
    (have h : ∑' c : (Q.lumpedRow π a).support, Q.lumpedRow π a c = 1 := by
      rw [tsum_subtype_eq_of_support_subset (s := (Q.lumpedRow π a).support) subset_rfl]
      exact (Q.lumpedRow π a).tsum_coe
    h)⟩

@[simp]
theorem ProperLaw.lumpedSkeleton_mult (Q : G.ProperLaw) (π : V → W) (a : W)
    (c : (Q.lumpedSkeleton π).Production a) : (Q.lumpedSkeleton π).mult a c = c.1 := rfl

theorem ProperLaw.lumpedLaw_rows (Q : G.ProperLaw) (π : V → W) (a : W)
    (c : (Q.lumpedSkeleton π).Production a) : (Q.lumpedLaw π).rows a c = Q.lumpedRow π a c.1 :=
  rfl

/-- **The quotient law is strictly positive.** -/
theorem ProperLaw.isPositiveLaw_lumpedLaw (Q : G.ProperLaw) (π : V → W) :
    IsPositiveLaw (Q.lumpedLaw π) := fun _ c =>
  pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 c.2)

/-- A sum over the productions of the lumped skeleton at `a` is a sum over all count vectors,
weighted by the lumped row. -/
theorem ProperLaw.tsum_lumpedLaw_mul (Q : G.ProperLaw) (π : V → W) (a : W)
    (g : (W →₀ ℕ) → ℝ≥0∞) :
    ∑' c : (Q.lumpedSkeleton π).Production a, (Q.lumpedLaw π).rows a c * g c.1 =
      ∑' c, Q.lumpedRow π a c * g c :=
  have h : ∑' c : (Q.lumpedRow π a).support, Q.lumpedRow π a c * g c =
      ∑' c, Q.lumpedRow π a c * g c := by
    refine tsum_subtype_eq_of_support_subset (f := fun c => Q.lumpedRow π a c * g c)
      fun c hc => ?_
    rw [PMF.mem_support_iff]
    intro h0
    exact hc (by simp [h0])
  h

/-- **A lumpable law lumps onto its quotient law** along `π`. -/
theorem ProperLaw.isLumpingOf_lumpedLaw {Q : G.ProperLaw} {π : V → W}
    (h : G.IsLumpable Q.rows π) :
    G.IsLumpingOf (Q.lumpedSkeleton π) π Q.rows (Q.lumpedLaw π).rows := by
  classical
  intro R c
  have h1 := Q.tsum_lumpedLaw_mul π (π R) fun c' => if c' = c then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1
  calc (∑' p, if (G.mult R p).mapDomain π = c then Q.rows R p else 0)
      = Q.lumpedRow π (π R) c := by rw [lumpedRow_eq_classCountLaw h R, classCountLaw_apply]
    _ = ∑' c', if c' = c then Q.lumpedRow π (π R) c' else 0 :=
        ((tsum_eq_single c fun c' hc' => if_neg hc').trans (if_pos rfl)).symm
    _ = _ := h1.symm

/-- **The mean matrix of the quotient law is `M_𝔓`**, the mean matrix of the class counts, for
every law. -/
theorem ProperLaw.meanMatrix_lumpedLaw (Q : G.ProperLaw) (π : V → W) :
    (Q.lumpedSkeleton π).meanMatrix (Q.lumpedLaw π).rows = G.lumpedMeanMatrix Q.rows π := by
  classical
  funext a b
  rw [meanMatrix_apply]
  have h1 := Q.tsum_lumpedLaw_mul π a fun c => (c b : ℝ≥0∞)
  simp only [lumpedSkeleton_mult] at h1 ⊢
  rw [h1, lumpedMeanMatrix]
  by_cases hex : ∃ R, π R = a
  · rw [dif_pos hex, lumpedRow, dif_pos hex, classCountMean]
    have h2 := ENNReal.tsum_mul_comp_eq_tsum_fiber (Q.rows hex.choose)
      (fun p => (G.mult hex.choose p).mapDomain π) fun c => (c b : ℝ≥0∞)
    rw [h2]
    rfl
  · rw [dif_neg hex, lumpedRow, dif_neg hex]
    rw [tsum_eq_single 0 fun c hc => by simp [PMF.pure_apply, hc]]
    simp

end CountableSkeleton

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

open Classical in
/-- The class-count law at a chosen rule of the class is the lumped row there. Here the map `π` from
the rules to the classes is onto. -/
theorem lumpedRow_surjInv (Q : G.ProperLaw) {π : V → W} (hπ : Function.Surjective π) (a : W) :
    Q.lumpedRow π a = Q.classCountLaw π (Function.surjInv hπ a) := by
  rw [ProperLaw.lumpedRow, dif_pos (hπ a)]
  rfl

end CountableSkeleton

end PricedGrammars

end
