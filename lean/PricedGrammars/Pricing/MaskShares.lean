/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Skeleton.Masks

/-!
# Masks at a general charge and general shares: the kept-set restriction and the
production-count-kept operator

A *mask* is a kept set `K` (`Skeleton.KeptSet`): at every rule a subset `K R` of the productions,
nonempty at every rule. The mask operation restricts the grammar to the survivors (the subgraph
`Skeleton.maskSub K`, multiplicities inherited), restricts the charge to them, reruns the gate (the
productivity test) on the restricted skeleton (`(G.maskSub K).Productive`), and re-solves with a
share vector on the survivors. This file names those objects at an arbitrary charge `γ` and
arbitrary shares, and, separately, the *production-count-kept* operator
`Φ^A_{γ,m}(x)(R) = n_R / Σ_{p ∈ A R} m_p·γ_x(p)⁻¹`, which keeps the full production count `n_R` and
the full grammar's shares on the survivors. The production-count-kept operator is NOT the mask
operation: where a rule removes a production its shares on the survivors sum to less than `n_R`, and
its induced law over-reports the expected charge at the rules from which a removed production is
reachable (at a positive charge, a share vector and a productive restricted skeleton,
`Skeleton.productionCountKeptLaw_theory_of_isShareVector`). Beyond naming those objects, the file
proves how they read on the restricted grammar: a function extended by zero off the kept set is
invisible to the mean matrix, charge vector and expected charge of a law, and the
production-count-kept operator, from-zero solve and law are the operator, from-zero solve and
pricing output of the restricted grammar at the rescaled shares.

## Main definitions

* `Skeleton.maskRestrict`, `Skeleton.maskCharge` — a function on productions read on
  the survivors; the charge of the restricted grammar.
* `Skeleton.IsMaskShare` — shares on the survivors: positive, summing to the full production
  count `n_R` at every rule.
* `Skeleton.maskSubShares` — the same shares rescaled by `k_R/n_R` (`k_R = |K R|`), a family on the
  restricted grammar summing to its own production count `k_R` when the shares on the survivors sum
  to `n_R`.
* `Skeleton.maskChargedLfp`, `Skeleton.maskExtend`, `Skeleton.maskLaw` —
  the from-zero solve on the restricted grammar, extension by zero off the kept set, and the pricing
  output of that solve extended by zero.
* `Skeleton.faceShares` — a closed share vector read on its support (given a proof that the
  support keeps a production at every rule); the mask's from-zero solve at
  it is the solve of the face at `Skeleton.faceMult` (`maskChargedLfp_faceShares`).
* `Skeleton.productionCountKeptPhi`, `Skeleton.productionCountKeptChargedLfp`,
  `Skeleton.productionCountKeptLaw`, `Skeleton.productionCountKeptExcess` — the
  production-count-kept operator, its from-zero supremum, its induced
  law extended by zero, and the over-report source `(1 − Σ_{p ∈ A R} m_p/n_R)·Γ̄^A(R)`.

## Main results

Besides the definitional lemmas — unfolding equations, the production charge of the restricted
charge, the identification of the face's solve with the mask solve, and the sum form of the
production-count-kept operator over the restricted grammar:

* `Skeleton.sum_maskExtend_mul`, `Skeleton.maskRestrict_maskExtend`,
  `Skeleton.meanMatrix_maskExtend`, `Skeleton.chargePerNode_maskExtend`,
  `Skeleton.expectedCharge_maskExtend`, `Skeleton.isSubcriticalLaw_maskExtend_iff`,
  `Skeleton.isProperLaw_maskExtend` — the mean matrix, charge vector, expected charge and
  subcriticality of a law on `G_K` extended by zero are those on `G_K`, and a proper law on `G_K`
  stays proper.
* `Skeleton.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict`,
  `Skeleton.chargedPhiAtShares_maskSub_maskSubShares`,
  `Skeleton.productionCountKeptPhi_equalShares`,
  `Skeleton.productionCountKeptChargedLfp_eq_chargedLfp`,
  `Skeleton.productionCountKeptLaw_eq_maskExtend`,
  `Skeleton.maskSubShares_maskRestrict_equalShares` — the production-count-kept objects are
  objects of `G_K` at the rescaled shares.
* `Skeleton.isShareVector_maskSubShares` — rescaled mask shares form a share vector of
  `G_K`.
* `Skeleton.productionCountKeptExcess_equalShares` — at unit shares the over-report source is
  the defect of the constant shares `k_R/n_R` on `G_K`.
* `Skeleton.isPositiveCharge_maskCharge`, `Skeleton.isShareVector_faceMult`,
  `Skeleton.productive_of_productive_maskSub` — the face of a closed share vector inherits
  a positive charge and its own share vector; and a productive face sits inside a productive
  skeleton.

## Modeling decisions

* **Types.** Functions on productions are written `∀ R, G.Production R → ℝ` (and
  `∀ R, (G.maskSub A).Production R → ℝ` on the restricted grammar), the same types as the operator
  layer; the charge is a separate argument and the `cost` field is never read.
* **Two share conventions for the mask, one operator.** `IsMaskShare A m'` is the convention in
  which shares on the survivors sum to the full production count `n_R`, read with numerator `n_R`.
  `maskSubShares A m'` rescales by `k_R/n_R`, giving a family summing to `k_R`, the share
  normalization of the restricted grammar itself; the from-zero solve `maskChargedLfp` is
  `chargedLfp` of `maskSub A` at `maskCharge γ A` and `maskSubShares A m'`. That the two
  conventions give the same operator is `chargedPhiAtShares_maskSub_maskSubShares`.
* **The kept set is a type.** Every object on the restricted grammar takes a kept set
  `K : G.KeptSet` (a family with the proof that it keeps a production at every rule),
  read as its family `⇑K` where a statement reads it on `G`. The production-count-kept
  operator, solve, law and over-report source are defined for every family `A` of finsets, which
  may empty a rule; only their identifications with objects of the restricted grammar take a kept
  set. The face objects (`faceShares`) take the proof that the support keeps, and build the kept
  set from it (`Skeleton.supportOf`).
* **Extension by zero** uses classical decidability of `p ∈ A R`.
* **The production-count-kept from-zero solve without an existence theorem.**
  `productionCountKeptChargedLfp γ m A R` is the real supremum of `(Φ^A_{γ,m})^[k](0)(R)`. JUNK
  VALUE: `0` where the orbit is unbounded above. The
  operator itself has JUNK VALUE `0` at a rule whose harmonic sum
  over `A R` vanishes (in particular `A R = ∅`), by Lean's `a / 0 = 0`.
* **Laws are outputs.** `maskLaw` and `productionCountKeptLaw` are `chargedPAtShares`
  read at the respective solutions, `0` off the kept set; they inherit the junk values of the
  solutions. No
  law is installed as input anywhere.
* **The over-report source.**
  `productionCountKeptExcess γ m A R = (1 − (Σ_{p ∈ A R} m_p)/n_R)·Γ̄^A(R)`;
  at unit shares the factor is `1 − k_R/n_R`.

## Scope

Objects and how they read on the restricted grammar. Nothing here proves that the
production-count-kept operator has a fixed point, that `productionCountKeptChargedLfp` or
`maskChargedLfp` is one, that either law is proper, positive or subcritical, the over-report
identity, that closed faces are masks at a general charge, or any statement about the gate (the
productivity test of the restricted skeleton) beyond naming it and
`Skeleton.productive_of_productive_maskSub`. The transport results for an external law are stated
for an arbitrary law on the restricted grammar of a kept set, with no further hypothesis. The
restricted grammar is not formed for a mask that empties a rule. No probability row is formed,
tilted, mixed or floored.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Kept sets and restriction to the survivors -/

/-- A function on the productions of `G` read on the survivors of the kept set `K`, as a
function on the productions of the restricted grammar `maskSub K`. -/
def maskRestrict (K : G.KeptSet) (f : ∀ R, G.Production R → ℝ) :
    ∀ R, (G.maskSub K).Production R → ℝ :=
  fun R p => f R p.1

/-- Unfolding the restriction. -/
@[simp]
lemma maskRestrict_apply (K : G.KeptSet) (f : ∀ R, G.Production R → ℝ) (R : V)
    (p : (G.maskSub K).Production R) : G.maskRestrict K f R p = f R p.1 := rfl

/-- **The charge of the restricted grammar**: the charge `γ` inherited by the survivors. -/
def maskCharge (γ : ∀ R, G.Production R → ℝ) (K : G.KeptSet) :
    ∀ R, (G.maskSub K).Production R → ℝ :=
  G.maskRestrict K γ

/-- Unfolding the restricted charge. -/
@[simp]
lemma maskCharge_apply (γ : ∀ R, G.Production R → ℝ) (K : G.KeptSet) (R : V)
    (p : (G.maskSub K).Production R) : G.maskCharge γ K R p = γ R p.1 := rfl

/-- The production charge of the restricted charge on the restricted grammar is the production
charge on `G`. -/
lemma prodCharge_maskCharge (γ : ∀ R, G.Production R → ℝ) (K : G.KeptSet) (x : V
    → ℝ)
    {R : V} (p : (G.maskSub K).Production R) :
    (G.maskSub K).prodCharge (G.maskCharge γ K) x p = G.prodCharge γ x p.1 := rfl

/-! ### Shares on the survivors and the from-zero solve -/

/-- **Shares of the mask** in the full-production-count convention: positive on every survivor, and
summing to the full production count `n_R` over the survivors at every rule of `G`. -/
def IsMaskShare (K : G.KeptSet) (m' : ∀ R, (G.maskSub K).Production R → ℝ) : Prop
    :=
  (∀ R (p : (G.maskSub K).Production R), 0 < m' R p) ∧
    ∀ R, ∑ p : (G.maskSub K).Production R, m' R p = (G.n R : ℝ)

/-- **Mask shares in the restricted grammar's own normalization**: `m'_p·k_R/n_R` with
`k_R = |K R|`, which sums to `k_R` when `m'` sums to `n_R`. -/
noncomputable def maskSubShares (K : G.KeptSet)
    (m' : ∀ R, (G.maskSub K).Production R → ℝ) : ∀ R, (G.maskSub K).Production R → ℝ :=
  fun R p => (G.maskDeg K R : ℝ) / (G.n R : ℝ) * m' R p

/-- Unfolding the rescaled mask shares. -/
lemma maskSubShares_apply (K : G.KeptSet) (m' : ∀ R, (G.maskSub K).Production R
    → ℝ)
    (R : V) (p : (G.maskSub K).Production R) :
    G.maskSubShares K m' R p = (G.maskDeg K R : ℝ) / (G.n R : ℝ) * m' R p := rfl

/-- **The from-zero solve of the mask**: that of the restricted grammar at the
restricted charge and the rescaled mask shares. It inherits the junk value of `chargedLfp`
(`0` at a coordinate whose orbit is unbounded above). -/
noncomputable def maskChargedLfp (γ : ∀ R, G.Production R → ℝ) (K : G.KeptSet)
    (m' : ∀ R, (G.maskSub K).Production R → ℝ) : V → ℝ :=
  (G.maskSub K).chargedLfp (G.maskCharge γ K) (G.maskSubShares K m')

open Classical in
/-- **Extension by zero** of a function on the survivors to all productions of `G`: its value
on a kept production, `0` on a production outside `K R`. -/
noncomputable def maskExtend (K : G.KeptSet)
    (f : ∀ R, (G.maskSub K).Production R → ℝ) : ∀ R, G.Production R → ℝ :=
  fun R p => if h : p ∈ K R then f R ⟨p, h⟩ else 0

/-- Extension by zero on a kept production. -/
lemma maskExtend_of_mem (K : G.KeptSet) (f : ∀ R, (G.maskSub K).Production R → ℝ)
    {R : V} {p : G.Production R} (h : p ∈ K R) : G.maskExtend K f R p = f R ⟨p, h⟩ := by
  classical
  simp only [maskExtend, dif_pos h]

/-- Extension by zero off the kept set. -/
lemma maskExtend_of_notMem (K : G.KeptSet) (f : ∀ R, (G.maskSub K).Production R
    → ℝ)
    {R : V} {p : G.Production R} (h : p ∉ K R) : G.maskExtend K f R p = 0 := by
  classical
  simp only [maskExtend, dif_neg h]

/-- **The pricing output of the mask, extended by zero**: on a kept production the assignment
`m''_p·Γ̄(R)/(k_R·Γ̄(p))` of the restricted grammar at the from-zero
solve `Γ̄ = maskChargedLfp γ K m'` and `m'' = maskSubShares K m'`; `0` off the kept set. It
inherits the junk values of the
from-zero solve and of `chargedPAtShares`. -/
noncomputable def maskLaw (γ : ∀ R, G.Production R → ℝ) (K : G.KeptSet)
    (m' : ∀ R, (G.maskSub K).Production R → ℝ) : ∀ R, G.Production R → ℝ :=
  G.maskExtend K fun _ p =>
    (G.maskSub K).chargedPAtShares (G.maskCharge γ K) (G.maskSubShares K m')
      (G.maskChargedLfp γ K m') p

/-! ### Closed faces -/

/-- **The shares of a closed face** in the full-production-count convention: a closed share vector
`m̄` read on its support `supportOf m̄ hA`, where `hA` says that the support keeps a production at
every rule. -/
noncomputable def faceShares (mbar : ∀ R, G.Production R → ℝ)
    (hA : G.IsKeptSet (G.supportMask mbar)) :
    ∀ R, (G.maskSub (G.supportOf mbar hA)).Production R → ℝ :=
  G.maskRestrict (G.supportOf mbar hA) mbar

/-- The solve of a closed face at its own share vector `faceMult` is the mask's from-zero solve on
its support at the face shares. -/
lemma maskChargedLfp_faceShares (γ mbar : ∀ R, G.Production R → ℝ)
    (hA : G.IsKeptSet (G.supportMask mbar)) :
    G.maskChargedLfp γ (G.supportOf mbar hA) (G.faceShares mbar hA) =
      (G.maskSub (G.supportOf mbar hA)).chargedLfp (G.maskCharge γ (G.supportOf mbar hA))
        (G.faceMult mbar hA) := rfl

/-! ### The production-count-kept operator (the over-reporting convention) -/

/-- **The production-count-kept operator** `Φ^A_{γ,m}(x)(R) = n_R / Σ_{p ∈ A R} m_p·γ_x(p)⁻¹`: the
full production count `n_R` and the full grammar's shares `m`, summed over the survivors only. This
is not the mask operation (whose shares on the survivors sum to `n_R`): at a positive charge, a
share vector and a productive restricted skeleton its induced law over-reports the expected charge
at the rules from which a removed production is reachable
(`Skeleton.productionCountKeptLaw_theory_of_isShareVector`). JUNK VALUE: `0` at a rule whose sum
over `A R` vanishes (Lean's `a / 0 = 0`; in particular when `A R = ∅`). -/
noncomputable def productionCountKeptPhi (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R, Finset
    (G.Production R))
    (x : V → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p ∈ A R, m R p * (G.prodCharge γ x p)⁻¹

/-- The production-count-kept operator at a rule. -/
lemma productionCountKeptPhi_apply (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R, Finset
    (G.Production R))
    (x : V → ℝ) {R : V} :
    G.productionCountKeptPhi γ m A x R = (G.n R : ℝ) / ∑ p ∈ A R, m R p * (G.prodCharge γ x p)⁻¹ :=
  rfl

/-- The production-count-kept operator of a kept set as a sum over the productions of the
restricted grammar, at the restricted charge and the restricted shares, with the full production
count `n_R` of `G` in front. -/
lemma productionCountKeptPhi_eq_sum_maskSub (γ m : ∀ R, G.Production R → ℝ) (K : G.KeptSet)
    (x : V → ℝ) (R : V) :
    G.productionCountKeptPhi γ m K x R =
      (G.n R : ℝ) / ∑ p : (G.maskSub K).Production R,
        G.maskRestrict K m R p * ((G.maskSub K).prodCharge (G.maskCharge γ K) x p)⁻¹ := by
  rw [productionCountKeptPhi]
  congr 1
  exact (Finset.sum_coe_sort (K R) fun p => m R p * (G.prodCharge γ x p)⁻¹).symm

/-- **The production-count-kept from-zero solve** `Γ̄^A(R) := sup_k (Φ^A_{γ,m})^[k](0)(R)`, the real
supremum of the synchronous iterates from zero. JUNK VALUE: `0` at a coordinate whose orbit is
unbounded above. No positivity of `γ` or `m` and no productivity of the restricted grammar is
assumed. -/
noncomputable def productionCountKeptChargedLfp (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R,
    Finset (G.Production R))
    (R : V) : ℝ :=
  ⨆ k : ℕ, ((G.productionCountKeptPhi γ m A)^[k] 0) R

/-- Unfolding the production-count-kept from-zero solve. -/
lemma productionCountKeptChargedLfp_apply (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R,
    Finset (G.Production R)) (R : V) :
    G.productionCountKeptChargedLfp γ m A R = ⨆ k : ℕ,
        ((G.productionCountKeptPhi γ m A)^[k] 0) R := rfl

open Classical in
/-- **The production-count-kept law**, extended by zero: on a kept production `p ∈ A R`,
`m_p·Γ̄^A(R)/(n_R·γ_{Γ̄^A}(p))` at the production-count-kept from-zero solve
`Γ̄^A = productionCountKeptChargedLfp γ m A`; `0` off the kept set. An output, the
over-reporting convention; it inherits the junk values of `productionCountKeptChargedLfp` and of
`chargedPAtShares`. -/
noncomputable def productionCountKeptLaw (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R, Finset
    (G.Production R)) :
    ∀ R, G.Production R → ℝ :=
  fun _ p => if p ∈ A _ then G.chargedPAtShares γ m (G.productionCountKeptChargedLfp γ m A) p else 0

/-- The production-count-kept law on a kept production. -/
lemma productionCountKeptLaw_of_mem (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R, Finset (G.Production
    R)) {R : V}
    {p : G.Production R} (h : p ∈ A R) :
    G.productionCountKeptLaw γ m A R p
        = G.chargedPAtShares γ m (G.productionCountKeptChargedLfp γ m A) p := by
  classical
  simp only [productionCountKeptLaw, if_pos h]

/-- The production-count-kept law vanishes off the kept set. -/
lemma productionCountKeptLaw_of_notMem (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R,
    Finset (G.Production R)) {R : V}
    {p : G.Production R} (h : p ∉ A R) : G.productionCountKeptLaw γ m A R p = 0 := by
  classical
  simp only [productionCountKeptLaw, if_neg h]

/-- **The over-report source** of the production-count-kept convention:
`ζ(R) = (1 − (Σ_{p ∈ A R} m_p)/n_R)·Γ̄^A(R)`, the share mass missing from the survivors times the
production-count-kept from-zero solve (at unit shares `(1 − k_R/n_R)·Γ̄^A(R)`). -/
noncomputable def productionCountKeptExcess (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R, Finset
    (G.Production R)) :
    V → ℝ :=
  fun R => (1 - (∑ p ∈ A R, m R p) / (G.n R : ℝ)) * G.productionCountKeptChargedLfp γ m A R

/-- Unfolding the over-report source. -/
lemma productionCountKeptExcess_apply (γ m : ∀ R, G.Production R → ℝ) (A : ∀ R,
    Finset (G.Production R)) (R : V) :
    G.productionCountKeptExcess γ m A R =
      (1 - (∑ p ∈ A R, m R p) / (G.n R : ℝ)) * G.productionCountKeptChargedLfp γ m A R := rfl

section Mask

variable (K : G.KeptSet)

/-! ### Extension by zero of an external law -/

/-- A sum over the productions of `G` of a function extended by zero off the kept set, against
any weight, is the sum over the productions of the restricted grammar. -/
theorem sum_maskExtend_mul (f : (G.maskSub K).ProdFun) (R : V) (g : G.Production R → ℝ) :
    ∑ p : G.Production R, G.maskExtend K f R p * g p =
      ∑ p : (G.maskSub K).Production R, f R p * g p.1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (K R)) fun p _ hp => by
    rw [G.maskExtend_of_notMem K f hp, zero_mul]]
  rw [← Finset.sum_coe_sort (K R)]
  exact Finset.sum_congr rfl fun p _ => by rw [G.maskExtend_of_mem K f p.2]

/-- Reading a function extended by zero back on the survivors gives the function. -/
theorem maskRestrict_maskExtend (f : (G.maskSub K).ProdFun) :
    G.maskRestrict K (G.maskExtend K f) = f := by
  funext R p
  exact G.maskExtend_of_mem K f p.2

/-- **The law's mean matrix does not see the removed productions**: the mean matrix on `G` of a
law on `G_K` extended by zero is its mean matrix on `G_K`. -/
theorem meanMatrix_maskExtend (Q : (G.maskSub K).ProdFun) :
    G.meanMatrix (G.maskExtend K Q) = (G.maskSub K).meanMatrix Q := by
  ext R S
  rw [meanMatrix_apply, meanMatrix_apply]
  exact G.sum_maskExtend_mul K Q R fun p => (G.mult R p S : ℝ)

/-- The charge vector `d^γ_Q` on `G` of a law on `G_K` extended by zero is its charge vector on
`G_K` at the inherited charge. -/
theorem chargePerNode_maskExtend (γ : G.ProdFun) (Q : (G.maskSub K).ProdFun) :
    G.chargePerNode γ (G.maskExtend K Q) = (G.maskSub K).chargePerNode (G.maskCharge γ K) Q := by
  funext R
  rw [chargePerNode_apply, chargePerNode_apply]
  exact G.sum_maskExtend_mul K Q R (γ R)

/-- The law on `G_K` extended by zero is proper on `G` when it is proper on `G_K`, at a kept
set. -/
theorem isProperLaw_maskExtend {Q : (G.maskSub K).ProdFun}
    (hQ : (G.maskSub K).IsProperLaw Q) : G.IsProperLaw (G.maskExtend K Q) := by
  classical
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · by_cases h : p ∈ K R
    · rw [G.maskExtend_of_mem K Q h]
      exact hQ.1 R ⟨p, h⟩
    · rw [G.maskExtend_of_notMem K Q h]
  · have h := G.sum_maskExtend_mul K Q R fun _ => 1
    simp only [mul_one] at h
    rw [h]
    exact hQ.2 R

section ExpectedCharge

variable [DecidableEq V]

/-- The accumulated charge on `G` of a law on `G_K` extended by zero is its
accumulated charge on `G_K` at the inherited charge. -/
theorem expectedCharge_maskExtend (γ : G.ProdFun) (Q : (G.maskSub K).ProdFun) :
    G.expectedCharge γ (G.maskExtend K Q)
        = (G.maskSub K).expectedCharge (G.maskCharge γ K) Q := by
  rw [expectedCharge, expectedCharge, meanMatrix_maskExtend, chargePerNode_maskExtend]

/-- A law on `G_K` extended by zero is subcritical on `G` iff it is subcritical on `G_K`. -/
theorem isSubcriticalLaw_maskExtend_iff (Q : (G.maskSub K).ProdFun) :
    G.IsSubcriticalLaw (G.maskExtend K Q) ↔ (G.maskSub K).IsSubcriticalLaw Q := by
  change spectralRadius ℂ ((G.meanMatrix (G.maskExtend K Q)).map Complex.ofReal) < 1 ↔
    spectralRadius ℂ (((G.maskSub K).meanMatrix Q).map Complex.ofReal) < 1
  rw [meanMatrix_maskExtend]

end ExpectedCharge

/-! ### The operator of the restricted grammar at rescaled shares -/

/-- **The restricted grammar at rescaled shares is the production-count-kept operator**: for every
family `m` on the productions of `G`, the operator of `G_K` at the inherited charge and the shares
`m_p·k_R/n_R` on the survivors is the operator with numerator `n_R` and shares `m` summed over the
survivors. -/
theorem chargedPhiAtShares_maskSub_maskSubShares_maskRestrict (γ m : G.ProdFun) :
    (G.maskSub K).chargedPhiAtShares (G.maskCharge γ K) (G.maskSubShares K (G.maskRestrict K m)) =
      G.productionCountKeptPhi γ m K := by
  funext x R
  have hn : G.n R ≠ 0 := Fintype.card_ne_zero
  have hk : G.maskDeg K R ≠ 0 := fun h => Fintype.card_ne_zero ((G.maskSub_n K R).trans h)
  rw [productionCountKeptPhi_eq_sum_maskSub, chargedPhiAtShares, G.maskSub_n K]
  simp only [maskSubShares_apply]
  · have hsum : ∑ p : (G.maskSub K).Production R, (G.maskDeg K R : ℝ) / (G.n R : ℝ) *
        G.maskRestrict K m R p * ((G.maskSub K).prodCharge (G.maskCharge γ K) x p)⁻¹ =
        (G.maskDeg K R : ℝ) / (G.n R : ℝ) * ∑ p : (G.maskSub K).Production R,
          G.maskRestrict K m R p * ((G.maskSub K).prodCharge (G.maskCharge γ K) x p)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
    rw [hsum]
    rcases eq_or_ne (∑ p : (G.maskSub K).Production R,
        G.maskRestrict K m R p * ((G.maskSub K).prodCharge (G.maskCharge γ K) x p)⁻¹) 0 with
      hS | hS
    · rw [hS, mul_zero, div_zero, div_zero]
    · have hnR : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      have hkR : (G.maskDeg K R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
      field_simp

/-- **The operator of the restricted grammar at rescaled mask shares**: at shares `m'` on the
survivors, the operator of `G_K` at the rescaled shares `maskSubShares K m'` is the operator with
numerator `n_R` and the shares `m'` extended by zero. -/
theorem chargedPhiAtShares_maskSub_maskSubShares (γ : G.ProdFun) (m' : (G.maskSub K).ProdFun) :
    (G.maskSub K).chargedPhiAtShares (G.maskCharge γ K) (G.maskSubShares K m') =
      G.productionCountKeptPhi γ (G.maskExtend K m') K := by
  rw [← chargedPhiAtShares_maskSub_maskSubShares_maskRestrict, maskRestrict_maskExtend]

/-- The rescaled unit shares on the survivors are the constant shares `k_R/n_R`. -/
theorem maskSubShares_maskRestrict_equalShares :
    G.maskSubShares K (G.maskRestrict K G.equalShares) = G.maskMult K := by
  funext R p
  rw [maskSubShares_apply, maskRestrict_apply, maskMult]
  exact mul_one _

/-- **The production-count-kept operator at unit shares is the operator of `G_K` at the constant
shares `k_R/n_R`**, at the inherited charge. -/
theorem productionCountKeptPhi_equalShares (γ : G.ProdFun) :
    G.productionCountKeptPhi γ G.equalShares K =
      (G.maskSub K).chargedPhiAtShares (G.maskCharge γ K) (G.maskMult K) := by
  rw [← maskSubShares_maskRestrict_equalShares,
      chargedPhiAtShares_maskSub_maskSubShares_maskRestrict]

/-- The production-count-kept from-zero solve is the from-zero solve of `G_K` at the inherited
charge and the rescaled shares. -/
theorem productionCountKeptChargedLfp_eq_chargedLfp (γ m : G.ProdFun) :
    G.productionCountKeptChargedLfp γ m K =
      (G.maskSub K).chargedLfp (G.maskCharge γ K) (G.maskSubShares K
          (G.maskRestrict K m)) := by
  funext R
  rw [productionCountKeptChargedLfp_apply,
      chargedLfp_apply, chargedPhiAtShares_maskSub_maskSubShares_maskRestrict]

/-- **The production-count-kept law is the pricing output of `G_K` extended by zero**, at the
inherited charge, the rescaled shares and the production-count-kept from-zero solve. -/
theorem productionCountKeptLaw_eq_maskExtend (γ m : G.ProdFun) :
    G.productionCountKeptLaw γ m K =
      G.maskExtend K ((G.maskSub K).pricingOutput (G.maskCharge γ K)
        (G.maskSubShares K (G.maskRestrict K m)) (G.productionCountKeptChargedLfp γ m K)) := by
  have hext : G.productionCountKeptLaw γ m K = G.maskExtend K fun _ p =>
      G.chargedPAtShares γ m (G.productionCountKeptChargedLfp γ m K) p.1 := by
    funext R p
    by_cases hp : p ∈ K R
    · rw [G.productionCountKeptLaw_of_mem γ m K hp, G.maskExtend_of_mem K _ hp]
    · rw [G.productionCountKeptLaw_of_notMem γ m K hp, G.maskExtend_of_notMem K _ hp]
  rw [hext]
  congr 1
  funext R p
  rw [pricingOutput_apply, maskSubShares_apply, maskRestrict_apply, G.maskSub_n K,
    prodCharge_maskCharge]
  have hk : (G.maskDeg K R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p.1, p.2⟩).ne'
  have hn : (G.n R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (lt_of_lt_of_le (Finset.card_pos.2 ⟨p.1, p.2⟩) (G.maskDeg_le_n K R)).ne'
  change m R p.1 * _ / ((G.n R : ℝ) * _) = _
  rcases eq_or_ne (G.prodCharge γ (G.productionCountKeptChargedLfp γ m K) p.1) 0 with hc | hc
  · rw [hc, mul_zero, mul_zero, div_zero, div_zero]
  · field_simp

/-- **Rescaled mask shares form a share vector of `G_K`**: shares positive on the survivors and
summing to `n_R` at every rule rescale by `k_R/n_R` to positive shares summing to `k_R`. -/
theorem isShareVector_maskSubShares {m' : (G.maskSub K).ProdFun} (hm' : G.IsMaskShare K m') :
    (G.maskSub K).IsShareVector (G.maskSubShares K m') := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · have hk : 0 < G.maskDeg K R := Finset.card_pos.2 ⟨p.1, p.2⟩
    have hn : 0 < G.n R := lt_of_lt_of_le hk (G.maskDeg_le_n K R)
    rw [maskSubShares_apply]
    exact mul_pos (div_pos (Nat.cast_pos.2 hk) (Nat.cast_pos.2 hn)) (hm'.1 R p)
  · have hn : G.n R ≠ 0 := Fintype.card_ne_zero
    simp only [maskSubShares_apply]
    rw [← Finset.mul_sum, hm'.2 R, G.maskSub_n K]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)

/-- The over-report source at unit shares is the defect of the constant shares `k_R/n_R` on `G_K`:
`(1 − (Σ_{p ∈ K R} 1)/n_R)·Γ̄^K(R) = (1 − (Σ_{p ∈ out_A(R)} k_R/n_R)/k_R)·Γ̄^K(R)` at every rule
(both quotients are `0` where `k_R = 0`). -/
theorem productionCountKeptExcess_equalShares (γ : G.ProdFun) :
    G.productionCountKeptExcess γ G.equalShares K = fun S =>
      (1 - (∑ p : (G.maskSub K).Production S, G.maskMult K S p) / ((G.maskSub K).n S : ℝ)) *
        G.productionCountKeptChargedLfp γ G.equalShares K S := by
  funext S
  rw [productionCountKeptExcess_apply]
  congr 2
  simp only [maskMult, equalShares, unitCharge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  rw [show Fintype.card ((G.maskSub K).Production S) = (G.maskSub K).n S from rfl, G.maskSub_n K]
  rw [show (K S).card = G.maskDeg K S from rfl]
  rcases eq_or_ne (G.maskDeg K S) 0 with hk | hk
  · simp [hk]
  · have hkR : (G.maskDeg K S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    field_simp

end Mask

/-! ### The face of a closed share vector, and the ambient skeleton -/

/-- The charge inherited by the face of a positive charge is positive. -/
theorem isPositiveCharge_maskCharge (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (K : G.KeptSet) : (G.maskSub K).IsPositiveCharge (G.maskCharge γ K) :=
  fun R p => hγ R p.1

/-- The face's own share vector is a share vector of the face. -/
theorem isShareVector_faceMult (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar) :
    (G.maskSub hmbar.support).IsShareVector (G.faceMult mbar hmbar.2.isKeptSet_supportMask) :=
  ⟨G.faceMult_pos mbar _, G.isShareNormalized_faceMult mbar hmbar.1 hmbar.2⟩

/-- **A productive face sits inside a productive skeleton.** On a skeleton, if the
face of a closed share vector is productive then so is the skeleton. -/
theorem productive_of_productive_maskSub (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar) (hface : (G.maskSub hmbar.support).Productive) :
    G.Productive := fun R =>
  G.isProductive_of_isMaskProductive (G.supportMask mbar)
    (G.isMaskProductive_of_isProductive_maskSub hmbar.support (hface R))

end Skeleton

open Filter Topology Asymptotics in
/-- **The rescaled shares of a kept set are positive unnormalised shares of the restricted
skeleton** (`IsUnnormalizedShares`). Here `m` is a vector of positive unnormalised shares. -/
theorem MaskChargeLimit.isUnnormalizedShares_maskSubShares_maskRestrict {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (K : G.KeptSet) : (G.maskSub K).IsUnnormalizedShares (G.maskSubShares K
    (G.maskRestrict K m)) := by
  intro R p
  rw [Skeleton.maskSubShares_apply, Skeleton.maskRestrict_apply]
  have hk : 0 < G.maskDeg K R := Finset.card_pos.2 ⟨p.1, p.2⟩
  have hn : 0 < G.n R := lt_of_lt_of_le hk (G.maskDeg_le_n K R)
  exact mul_pos (div_pos (Nat.cast_pos.2 hk) (Nat.cast_pos.2 hn)) (hm R p.1)

open Matrix in
open scoped ENNReal in
/-- **The pricing of a mask in the full-production-count convention.** On a kept production the
pricing output of the mask, extended by zero, is `m_p·Γ̄(R)/(n_R·Γ̄(p))`, with `Γ̄` the from-zero
solve of the mask, `Γ̄(p)` the production charge of `p` at `Γ̄`, at the charge `γ`, `m` the mask
shares and `n_R` the production count of `R` in the full skeleton. -/
theorem Skeleton.maskLaw_eq_of_mem {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (γ : G.ProdFun) (K : G.KeptSet)
    (m : (R : V) → (G.maskSub K).Production R → ℝ) {R : V} {p : G.Production R} (hp : p ∈ K R) :
        G.maskLaw γ K m
    R p = m R (Subtype.mk p hp) * G.maskChargedLfp γ K m R / ((↑(G.n R) : ℝ)
        * G.prodChargeFun γ
    (G.maskChargedLfp γ K m) R p) := by
  have hk : (G.maskDeg K R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p, hp⟩).ne'
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨p⟩).ne'
  unfold maskLaw
  rw [G.maskExtend_of_mem K _ hp]
  unfold chargedPAtShares
  have hc : (G.maskSub K).prodCharge (G.maskCharge γ K) (G.maskChargedLfp γ K m) ⟨p, hp⟩
      = G.prodCharge γ (G.maskChargedLfp γ K m) p := G.prodCharge_maskCharge γ K _ ⟨p, hp⟩
  simp only [maskSubShares, G.maskSub_n K]
  rw [hc]
  field_simp
  rfl

end PricedGrammars
