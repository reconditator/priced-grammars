/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Analysis.ENNRealPowSums

/-!
# The thinned skeleton and the thinned law on countable skeletons

The *references* of a production `p` of a countable skeleton are its `|p| = Σ_S c_p(S)` pairs of a
rule `S` and a position `i < c_p(S)`. The *thinned skeleton* `G^thin` has the rules of `G` and, for
every production `p` of a rule `R` and every set `A` of references of `p` (`A = ∅` included), one
production `(p, A)` of `R` whose references are the members of `A`, with the production data of `p`.
*Forgetting the thinning* sends `(p, A)` to `p`. For a row function `Q` (the rows of a law) and a
share scale `𝔰 ≥ 1`, the *thinned law at retention `1/𝔰`* is
`Q^thin_𝔰((p, A) | R) = Q(p|R)·𝔰^{-|A|}·(1 − 1/𝔰)^{|p| − |A|}`: each reference kept independently
with probability `1/𝔰`. It is a reading of `Q`, never installed, on `G` or on `G^thin`.

## Main definitions

* `CountableSkeleton.ChildRef` — the references of a production, a finite type.
* `CountableSkeleton.thinned` — the thinned skeleton `G^thin`.
* `CountableSkeleton.thinnedProdFun` — production data of `G` read on `G^thin` through forgetting
  the thinning (the charge of `G^thin` is `thinnedProdFun γ`).
* `CountableSkeleton.thinnedLaw`, `CountableSkeleton.ProperLaw.thinnedLaw` — the thinned law at
  retention `1/𝔰`, as rows and as a law at `𝔰 ≥ 1`.

## Main results

* `CountableSkeleton.card_childRef` — a production has `|p|` references.
* `CountableSkeleton.thinned_mult_apply`, `CountableSkeleton.thinned_mult_univ` — the references of
  `(p, A)`; keeping every reference recovers the multiplicities of `p`.
* `CountableSkeleton.sum_thinnedLaw` — at `𝔰 ≥ 1`, summed over the kept sets the thinned law
  returns `Q(p|R)`.
* `CountableSkeleton.thinned_meanMatrix_thinnedLaw` — at `𝔰 ≥ 1` the mean matrix of the thinned law
  is `𝔰⁻¹ • M_Q`.
* `CountableSkeleton.thinned_chargePerNode_thinnedLaw` — at `𝔰 ≥ 1` the charge per node of the
  thinned law at the charge read through forgetting the thinning is the charge per node of `Q`.

## Modeling decisions

* **References** are the pairs of a referenced rule `S` (a member of the support of the reference
  multiset) and an index below `c_p(S)`; there are finitely many, so `G^thin` has countably many
  productions at every rule.
* **The retention is `𝔰⁻¹`** with `𝔰 ∈ [0, ∞]` and the subtraction `1 − 𝔰⁻¹` of `ℝ≥0∞`; the thinned
  law is a probability row thinning `Q` at `𝔰 ≥ 1`, where `𝔰⁻¹ + (1 − 𝔰⁻¹) = 1`, which the
  statements carry. JUNK VALUE: at `𝔰 < 1` the complement is truncated to `0`.
* **A reading.** The thinned law is computed from `Q` and `𝔰`; it is not the pricing output of a
  charge and a share vector, and nothing here prices it or installs it.

## Scope

Nothing here relates the thinned law to the chart, to finishing, or to class D (the closure of
class D under thinning is a statement about these objects).

## Tags

countable skeleton, thinning, thinned law, retention, reference
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The references** of a production `p` of `R`: the pairs of a rule `S` referenced by `p` and an
index below `c_p(S)`. -/
abbrev ChildRef {R : V} (p : G.Production R) : Type _ :=
  Σ S : (G.mult R p).support, Fin (G.mult R p S)

/-- **The thinned skeleton** `G^thin`: at `R`, one production `(p, A)` for every production `p` of
`R` and every set `A` of references of `p`, its references the members of `A`. -/
def thinned : CountableSkeleton V where
  Production R := Σ p : G.Production R, Finset (G.ChildRef p)
  countable _ := inferInstance
  nonempty R := ⟨⟨(G.nonempty R).some, ∅⟩⟩
  mult _ q := ∑ i ∈ q.2, Finsupp.single (i.1 : V) 1

/-- **Production data read on the thinned skeleton** through forgetting the thinning:
`(p, A) ↦ f(p)`. -/
def thinnedProdFun {α : Type*} (f : ∀ R, G.Production R → α) : ∀ R, G.thinned.Production R → α :=
  fun R q => f R q.1

/-- **The thinned law at retention `1/𝔰`**: `Q(p|R)·𝔰^{-|A|}·(1 − 1/𝔰)^{|p| − |A|}` at `(p, A)`,
each reference of `p` kept independently with probability `1/𝔰`; a reading of `Q` at `𝔰 ≥ 1`.
Below `𝔰 = 1` the value is not a law (the subtraction truncates) and no theorem reads it. -/
def thinnedLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) :
    ∀ R, G.thinned.Production R → ℝ≥0∞ :=
  fun R q => Q R q.1 * s⁻¹ ^ q.2.card * (1 - s⁻¹) ^ (G.refCount q.1 - q.2.card)

variable {G}

theorem thinnedProdFun_apply {α : Type*} (f : ∀ R, G.Production R → α) (R : V)
    (p : G.Production R) (A : Finset (G.ChildRef p)) : G.thinnedProdFun f R ⟨p, A⟩ = f R p :=
  rfl

theorem thinnedLaw_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V)
    (p : G.Production R) (A : Finset (G.ChildRef p)) :
    G.thinnedLaw Q s R ⟨p, A⟩ = Q R p * s⁻¹ ^ A.card * (1 - s⁻¹) ^ (G.refCount p - A.card) := rfl

/-- **A production has `|p|` references.** -/
theorem card_childRef {R : V} (p : G.Production R) :
    Fintype.card (G.ChildRef p) = G.refCount p := by
  change Fintype.card (Σ S : (G.mult R p).support, Fin (G.mult R p S)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, refCount, Finsupp.degree]
  exact Finset.sum_coe_sort (G.mult R p).support fun S => G.mult R p S

open Classical in
/-- The references of `p` to the rule `S` number `c_p(S)`. -/
theorem card_filter_childRef {R : V} (p : G.Production R) (S : V) :
    (Finset.univ.filter fun i : G.ChildRef p => (i.1 : V) = S).card = G.mult R p S := by
  have hset : (Finset.univ.filter fun i : G.ChildRef p => (i.1 : V) = S) =
      (Finset.univ.filter fun a : (G.mult R p).support => (a : V) = S).sigma
        fun a => (Finset.univ : Finset (Fin (G.mult R p a))) := by
    ext i
    obtain ⟨a, b⟩ := i
    simp
  rw [hset, Finset.card_sigma, Finset.sum_filter]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_coe_sort (G.mult R p).support (fun x => if x = S then G.mult R p x else 0),
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

open Classical in
/-- **The references of a thinned production**: `(p, A)` references `S` once for every kept pair
`(S, i)`. -/
theorem thinned_mult_apply {R : V} (p : G.Production R) (A : Finset (G.ChildRef p)) (S : V) :
    G.thinned.mult R ⟨p, A⟩ S = (A.filter fun i => (i.1 : V) = S).card := by
  change (∑ i ∈ A, Finsupp.single (i.1 : V) 1) S = _
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

/-- **Keeping every reference recovers the reference multiset** of `p`. -/
theorem thinned_mult_univ {R : V} (p : G.Production R) :
    G.thinned.mult R ⟨p, Finset.univ⟩ = G.mult R p := by
  ext S
  rw [thinned_mult_apply, card_filter_childRef]

/-- **Summed over the kept sets, the thinned law returns `Q(p|R)`**, at `𝔰 ≥ 1`. -/
theorem sum_thinnedLaw (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs : 1 ≤ s) {R : V}
    (p : G.Production R) : ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ = Q R p := by
  simp only [thinnedLaw_apply, mul_assoc, ← Finset.mul_sum]
  rw [← card_childRef, ENNReal.sum_pow_mul_pow_eq_one (ENNReal.inv_le_one.mpr hs), mul_one]

/-- A sum over the productions of the thinned skeleton at `R` is a sum over the productions of `R`
of the finite sums over their kept sets. -/
theorem tsum_thinned_production {R : V} (f : G.thinned.Production R → ℝ≥0∞) :
    ∑' q, f q = ∑' p : G.Production R, ∑ A : Finset (G.ChildRef p), f ⟨p, A⟩ :=
  (ENNReal.tsum_sigma' (β := fun p : G.Production R => Finset (G.ChildRef p)) f).trans
    (tsum_congr fun _ => tsum_fintype _)

/-- **The thinned law of a law at `𝔰 ≥ 1`**, as a law on the thinned skeleton. -/
def ProperLaw.thinnedLaw (Q : G.ProperLaw) {s : ℝ≥0∞} (hs : 1 ≤ s) : G.thinned.ProperLaw where
  productionLaw R := ⟨G.thinnedLaw Q.rows s R, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_thinned_production]
    simp_rw [sum_thinnedLaw Q.rows hs]
    exact Q.tsum_rows R)⟩

@[simp]
theorem ProperLaw.thinnedLaw_rows (Q : G.ProperLaw) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    (Q.thinnedLaw hs).rows = G.thinnedLaw Q.rows s := rfl

/-- **The mean matrix of the thinned law is `𝔰⁻¹ • M_Q`**, at `𝔰 ≥ 1`. -/
theorem thinned_meanMatrix_thinnedLaw (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    G.thinned.meanMatrix (G.thinnedLaw Q s) = s⁻¹ • G.meanMatrix Q := by
  classical
  have hr : s⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hs
  ext R S
  rw [NonnegKernel.smul_kernel_apply, meanMatrix_apply, meanMatrix_apply]
  rw [tsum_thinned_production, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  set T := Finset.univ.filter fun i : G.ChildRef p => (i.1 : V) = S
  have hcount : ∀ A : Finset (G.ChildRef p),
      (G.thinned.mult R ⟨p, A⟩ S : ℝ≥0∞) = ∑ i ∈ T, if i ∈ A then (1 : ℝ≥0∞) else 0 := fun A => by
    rw [thinned_mult_apply, Finset.sum_boole, Nat.cast_inj]
    congr 1
    ext i
    simp [T, and_comm]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ i ∈ T, ∑ A : Finset (G.ChildRef p),
        G.thinnedLaw Q s R ⟨p, A⟩ * (if i ∈ A then (1 : ℝ≥0∞) else 0)
      = ∑ i ∈ T, Q R p * ∑ A : Finset (G.ChildRef p),
          (if i ∈ A then s⁻¹ ^ A.card * (1 - s⁻¹) ^ (Fintype.card (G.ChildRef p) - A.card)
            else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [thinnedLaw_apply, card_childRef]
        split_ifs <;> simp [mul_assoc]
    _ = s⁻¹ * (Q R p * (G.mult R p S : ℝ≥0∞)) := by
        simp_rw [ENNReal.sum_ite_mem_pow_mul_pow _ hr]
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_childRef]
        ring

/-- **The charge per node of the thinned law** at the charge read through forgetting the thinning is
the charge per node of `Q`, at `𝔰 ≥ 1`. -/
theorem thinned_chargePerNode_thinnedLaw (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    G.thinned.chargePerNode (G.thinnedProdFun γ) (G.thinnedLaw Q s) = G.chargePerNode γ Q := by
  funext R
  rw [chargePerNode_apply, chargePerNode_apply]
  rw [tsum_thinned_production]
  refine tsum_congr fun p => ?_
  change ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ * (γ R p : ℝ≥0∞) = _
  rw [← Finset.sum_mul, sum_thinnedLaw Q hs]

end CountableSkeleton

end PricedGrammars

end
