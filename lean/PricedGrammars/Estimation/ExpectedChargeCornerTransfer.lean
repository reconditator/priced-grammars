/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Estimation.ShrinkMargins
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# Corner transfer in expected charges and shares, and the lower corner attained

An external proper law `Q` on an admissible grammar is known only through a confidence box:
empirical rows `P̂` and radii `h ≥ 0`, with the event that every row of `Q` lies in its box. This
module collects, in one statement, what the box event transfers from the corners to the law, at a
general positive charge `γ`, on the priced skeleton `G.cutIf cut` (either arm). It also shows that
both corner operators are attained: the lower corner `Φ^dn(x)(R) = min_{q ∈ 𝔹_R} Σ_p q_p·γ_x(p)` of
`ExpectedChargeCertificates`, the infimum of a linear form over the box of the rule's empirical row,
is a minimum, as the upper corner is a maximum.

## Main results

* `CertifiedDecisions.expectedChargeCorner_transfer` — on the box event, for an admissible grammar:
  1. the corner matrices bracket the law's mean matrix `M_Q` entrywise;
  2. the corner operators `Φ^dn`, `Φ^up` bracket the law's operator `Φ_Q` (the affine map
     `x ↦ d^γ_Q + M_Q·x`) at every state;
  3. the upper corner operator is an attained maximum over the box row: some row of the box
     realises it, and it dominates every row of the box;
  4. both corner operators are monotone in the state;
  5. IF `Q` IS SUBCRITICAL, the iterates `(Φ^dn)^k(0)` lie below the accumulated charge `Γ̄^γ_Q`;
  6. every `u ≥ 0` with `Φ^up(u) ≤ u` bounds `Γ̄^γ_Q` from above, and the shares the chart reads off
     `Q` lie in the share enclosure over the box and the expected-charge bracket `[(Φ^dn)^k(0), u]`;
  7. no such `u` exists when the box contains a proper law with spectral radius above one.
* `CertifiedDecisions.expectedChargeCornerDn_attained` — for every grammar, every charge, either arm
  of the priced skeleton, empirical rows `P̂` that are rows at every rule and radii `h ≥ 0`: at
  every state `x` and every rule `R` carrying a production, some row `q` of the box `𝔹_R` has
  `Φ^dn(x)(R) = Σ_p q_p·γ_x(p)`, and `Φ^dn(x)(R) ≤ Σ_p q_p·γ_x(p)` for every row `q` of the box.
* `CertifiedDecisions.expectedChargeCorner_threshold` — under the same hypotheses on `P̂` and `h`,
  the corners, and at positive production charges the largest and the least share of a production
  over the box at a fixed state, are attained at rows that take one coordinatewise bound before a
  position of the sorted productions and the other after it.

## Modeling decisions

* The box is `ConfidenceBox.box (P̂ R) (h R)`: the rows (nonnegative, summing to one) within
  `h R` of `P̂ R` entrywise; it is compact and nonempty when `P̂ R` is a row and `h R ≥ 0`.
* The box, the corner matrices and the spectral radius of item 7 are read on `G`; the corner
  operators, the law's operator, the accumulated charge and the shares the chart reads off are read
  on the priced skeleton `G.cutIf cut`, whose productions are those of `G`. The two spectral radii
  agree for a nonnegative law (`ShrinkMargins.spectralRadius_meanMatrix_cutIf`). The corner
  objective is `Skeleton.prodChargeFun γ x R p = γ_x(p)`.
* The accumulated charge `expectedCharge` is a real Neumann series whose junk value is `0` where
  the series diverges; this is why item 5 carries the subcriticality hypothesis (see below).
* Lower-corner attainment reads neither an environment law, the box event, nor admissibility of the
  charge: it is a statement about the box and the objective alone.

## Scope

* Item 5 is proved only for a subcritical `Q`. Without that hypothesis the real series `Γ̄^γ_Q` can
  diverge, and `expectedCharge` then reads its junk value and not the accumulated charge.
* Items 6 and 7 need no subcriticality hypothesis: a nonnegative `u` with `Φ^up(u) ≤ u` is a
  supersolution of the law's operator, which itself forces subcriticality
  (`Skeleton.isSubcriticalLaw_of_sum_mul_prodChargeFun_le`).
* Only attainment is stated here for the corners; that they are attained at vertices of the box is
  `Dinkelbach.exists_extremePoints_box`, and that they are attained at threshold rows of the box is
  `CertifiedDecisions.expectedChargeCorner_threshold`. No claim is made that the enclosure is the
  smallest one.

## Tags

confidence box, corner operator, law's operator, share enclosure, abstention, attained minimum
-/

@[expose] public section
section CornerTransfer

open scoped BigOperators Matrix

namespace PricedGrammars

namespace CertifiedDecisions

open ProbabilityTheory.ConfidenceBox CornerTransfer Dinkelbach Skeleton

variable {V : Type*} [Fintype V]

/-- **Corner transfer, in expected charges and shares.** On the box event of an admissible grammar:
the corner matrices bracket the law's mean matrix; the corner operators `Φ^dn` and `Φ^up` bracket
the law's operator, the upper one is an attained maximum over the box row, and both are monotone;
for a subcritical law the iterates of the lower corner from `0` lie below the accumulated charge;
every `u ≥ 0` with `Φ^up(u) ≤ u` bounds the accumulated charge and encloses the shares the chart
reads off the law over the bracket `[(Φ^dn)^k(0), u]`; and no such `u` exists when the box contains
a supercritical proper law. Here the law is proper, the empirical rows are rows at every rule and
the radii are nonnegative, and the operators are those of the priced skeleton on either arm. -/
theorem expectedChargeCorner_transfer [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, ProbabilityTheory.ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hbox : G.RowsInBox Phat h Q) :
    (∀ R S, CornerTransfer.cornerDn G Phat h R S ≤ G.meanMatrix Q R S ∧
      G.meanMatrix Q R S ≤ CornerTransfer.cornerUp G Phat h R S) ∧
    (∀ (x : V → ℝ) (R : V),
      (G.cutIf cut).expectedChargeCornerDn γ Phat h x R
          ≤ (G.cutIf cut).expectedChargeOp γ Q x R ∧
        (G.cutIf cut).expectedChargeOp γ Q x R ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h x R) ∧
    (∀ (x : V → ℝ) (R : V),
      (∃ q : G.Production R → ℝ, ProbabilityTheory.ConfidenceBox.IsRow q ∧ q ∈
          ProbabilityTheory.ConfidenceBox.box (Phat R) (h R) ∧
        (G.cutIf cut).expectedChargeCornerUp γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      (∀ q : G.Production R → ℝ, q ∈
          ProbabilityTheory.ConfidenceBox.box (Phat R) (h R) →
        ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h x R)) ∧
    (∀ x y : V → ℝ, (∀ R, x R ≤ y R) → ∀ R,
      (G.cutIf cut).expectedChargeCornerUp γ Phat h x R ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h y R ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R ≤
          (G.cutIf cut).expectedChargeCornerDn γ Phat h y R) ∧
    (G.IsSubcriticalLaw Q → ∀ (k : ℕ) (R : V),
      ((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0 R ≤
        (G.cutIf cut).expectedCharge γ Q R) ∧
    (∀ u : V → ℝ, (∀ R, 0 ≤ u R) →
      (∀ R, (G.cutIf cut).expectedChargeCornerUp γ Phat h u R ≤ u R) →
      (∀ R, (G.cutIf cut).expectedCharge γ Q R ≤ u R) ∧
        ∀ (k : ℕ) (R : V) (p : G.Production R),
          (G.cutIf cut).shareEnclosureDn γ Phat h
              (((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0) u R p ≤
            (G.cutIf cut).chartInv γ Q R p ∧
          (G.cutIf cut).chartInv γ Q R p ≤
            (G.cutIf cut).shareEnclosureUp γ Phat h
              (((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0) u R p) ∧
    (∀ Q' : G.ProdFun, G.IsProperLaw Q' → G.RowsInBox Phat h Q' →
      1 < spectralRadius ℂ ((G.meanMatrix Q').map Complex.ofReal) →
      ¬ ∃ u : V → ℝ, (∀ R, 0 ≤ u R) ∧
        ∀ R, (G.cutIf cut).expectedChargeCornerUp γ Phat h u R ≤ u R) := by
  set H := G.cutIf cut
  have hγ : H.IsPositiveCharge γ := fun R p => hadm.charge_pos R p
  have hγ0 : ∀ R (p : H.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hQH : H.IsProperLaw Q := hQ
  have hboxH : H.RowsInBox Phat h Q := hbox
  -- the corner values are monotone in the objective
  have hsup : ∀ R (a b : G.Production R → ℝ), (∀ p, a p ≤ b p) →
      boxSup (Phat R) (h R) a ≤ boxSup (Phat R) (h R) b := by
    intro R a b hab
    obtain ⟨q, hq, hqa⟩ := exists_isGreatest_boxImage (hrow R) (hh R) a
    rw [hqa]
    exact (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hab p) (hq.1.nonneg p)).trans
      (le_boxSup b hq)
  have hinf : ∀ R (a b : G.Production R → ℝ), (∀ p, a p ≤ b p) →
      boxInf (Phat R) (h R) a ≤ boxInf (Phat R) (h R) b := by
    intro R a b hab
    obtain ⟨q, hq, hqb⟩ := exists_isLeast_boxImage (hrow R) (hh R) b
    rw [hqb]
    exact (boxInf_le a hq).trans
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hab p) (hq.1.nonneg p))
  refine ⟨fun R S => ⟨cornerDn_le_meanMatrix hbox R S,
      meanMatrix_le_cornerUp hbox R S⟩,
    fun x R => ⟨boxInf_le _ (hbox R), le_boxSup _ (hbox R)⟩,
    fun x R => ?_, fun x y hxy R => ⟨hsup R _ _ fun p => prodCharge_mono (G := H) (γ := γ) hxy p,
      hinf R _ _ fun p => prodCharge_mono (G := H) (γ := γ) hxy p⟩,
    fun hsub k R => expectedChargeCornerDn_iterate_le_expectedCharge hγ hQ.1
      (isSubcriticalLaw_cutIf G cut hQ.1 hsub) hboxH k R,
    fun u hu0 hu => ?_, fun Q' hQ' hbox' hρ ⟨u, hu0, hu⟩ => ?_⟩
  · obtain ⟨q, hq, hqa⟩ := exists_isGreatest_boxImage (hrow R) (hh R)
      (fun p => H.prodChargeFun γ x R p)
    exact ⟨⟨q, hq.1, hq, hqa⟩, fun q' hq' => le_boxSup _ hq'⟩
  · have hdoor : ∀ R, ∑ p, Q R p * H.prodChargeFun γ u R p ≤ u R := fun R =>
      (le_boxSup _ (hbox R)).trans (hu R)
    obtain ⟨hsubH, hEu⟩ := (H.expectedCharge_supersolution_and_coherence γ hγ Q hQH u hu0).1
        hdoor
    refine ⟨hEu, fun k R p => ?_⟩
    have hlo : ∀ S, 0 ≤ (H.expectedChargeCornerDn γ Phat h)^[k] 0 S := fun S =>
      expectedChargeCornerDn_iterate_nonneg (H := H) (γ := γ) (Phat := Phat) (h := h) hγ0
        hrow
        hh k S
    have hloE : ∀ S,
        (H.expectedChargeCornerDn γ Phat h)^[k] 0 S ≤ H.expectedCharge γ Q S := fun S =>
      expectedChargeCornerDn_iterate_le_expectedCharge (H := H) (γ := γ) (Q := Q) (Phat :=
          Phat) (h := h)
        hγ hQH.1 hsubH hboxH k S
    exact chartInv_mem_shareEnclosure (H := H) hγ0 hlo hsubH (hboxH R) hloE hEu p
  · have hdoor : ∀ R, ∑ p, Q' R p * H.prodChargeFun γ u R p ≤ u R := fun R =>
      (le_boxSup _ (hbox' R)).trans (hu R)
    have hsubH : H.IsSubcriticalLaw Q' :=
      H.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ hQ' hu0 hdoor
    have h1 : spectralRadius ℂ (((G.cutIf cut).meanMatrix Q').map Complex.ofReal) <
        1 := hsubH
    rw [ShrinkMargins.spectralRadius_meanMatrix_cutIf G cut hQ'.1] at h1
    exact absurd hρ (not_lt.2 h1.le)

end CertifiedDecisions

end PricedGrammars

end CornerTransfer

noncomputable section LowerCornerAttained

namespace PricedGrammars

namespace CertifiedDecisions

open ProbabilityTheory.ConfidenceBox CornerTransfer Dinkelbach Skeleton

variable {V : Type*} [Fintype V]

/-- **The lower corner operator is attained.** At every rule, some row of the confidence box
realises the lower corner value, and the lower corner value is at most the value of every row of the
box. Here the empirical rows are rows at every rule and the radii are nonnegative; the charge, the
state and the arm of the priced skeleton are arbitrary. -/
theorem expectedChargeCornerDn_attained [DecidableEq V] (G : Skeleton V) (γ : G.ProdFun)
    (cut : Bool) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) :
    ∀ (x : V → ℝ) (R : V),
      (∃ q : G.Production R → ℝ, IsRow q ∧ q ∈ box (Phat R) (h R) ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      (∀ q : G.Production R → ℝ, q ∈ box (Phat R) (h R) →
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R ≤
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) := by
  intro x R
  obtain ⟨q, hq, heq⟩ := exists_isLeast_boxImage (hrow R) (hh R)
    (fun p => (G.cutIf cut).prodChargeFun γ x R p)
  refine ⟨⟨q, hq.1, hq, ?_⟩, fun q' hq' => ?_⟩
  · exact heq
  · exact boxInf_le _ hq'

/-- **The corners and the extreme shares sit at threshold rows.** Let `e` list the productions of a
rule `R`. If it lists them in nondecreasing order of their charges at the state `x`, then the lower
corner `Φ^dn(x)(R)` is attained at a row of the box that takes the coordinatewise maxima before a
position and the coordinatewise minima after it, and the upper corner `Φ^up(x)(R)` at a row that
takes the minima before a position and the maxima after it. If the charges are positive and `e`
lists a production first and the others in nondecreasing order, then the share of the first
production read at `x` is largest over the box at a row of the first kind and smallest at a row of
the second kind. Here the empirical rows are rows at every rule and the radii are nonnegative; the
charge and the arm of the priced skeleton are arbitrary. -/
theorem expectedChargeCorner_threshold [DecidableEq V] (G : Skeleton V) (γ : G.ProdFun) (cut : Bool)
    (Phat : G.ProdFun) (h : V → ℝ) (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (x : V → ℝ) (R : V) {n : ℕ} (e : Fin (n + 1) ≃ G.Production R) :
    ((∀ i j, i ≤ j → (G.cutIf cut).prodChargeFun γ x R (e i) ≤
        (G.cutIf cut).prodChargeFun γ x R (e j)) →
      (∃ j, ∃ q ∈ box (Phat R) (h R), (∀ i, i < j → q (e i) = boxHi (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = boxLo (Phat R) (h R) (e i)) ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      ∃ j, ∃ q ∈ box (Phat R) (h R), (∀ i, i < j → q (e i) = boxLo (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = boxHi (Phat R) (h R) (e i)) ∧
        (G.cutIf cut).expectedChargeCornerUp γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
    ((∀ p : G.Production R, 0 < (G.cutIf cut).prodChargeFun γ x R p) →
      (∀ i j, 0 < i → i ≤ j → (G.cutIf cut).prodChargeFun γ x R (e i) ≤
        (G.cutIf cut).prodChargeFun γ x R (e j)) →
      (∃ j, ∃ q ∈ box (Phat R) (h R), (∀ i, i < j → q (e i) = boxHi (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = boxLo (Phat R) (h R) (e i)) ∧
        ∀ q' ∈ box (Phat R) (h R), (G.cutIf cut).rowShareAt γ x R q' (e 0) ≤
          (G.cutIf cut).rowShareAt γ x R q (e 0)) ∧
      ∃ j, ∃ q ∈ box (Phat R) (h R), (∀ i, i < j → q (e i) = boxLo (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = boxHi (Phat R) (h R) (e i)) ∧
        ∀ q' ∈ box (Phat R) (h R), (G.cutIf cut).rowShareAt γ x R q (e 0) ≤
          (G.cutIf cut).rowShareAt γ x R q' (e 0)) := by
  refine ⟨fun hmono => exists_threshold_boxInf_boxSup (hrow R) (hh R) e
    (a := fun p => (G.cutIf cut).prodChargeFun γ x R p) fun i j hij => hmono i j hij,
    fun hc hmono => ?_⟩
  have hs : ∀ q : G.Production R → ℝ, (G.cutIf cut).rowShareAt γ x R q (e 0) =
      ((G.cutIf cut).n R : ℝ) * (q (e 0) * (G.cutIf cut).prodChargeFun γ x R (e 0) /
        ∑ r : G.Production R, q r * (G.cutIf cut).prodChargeFun γ x R r) := fun q => by
    rw [← mul_div_assoc, ← mul_assoc]
    rfl
  obtain ⟨⟨j, q, hq, h1, h2, h3⟩, j', q', hq', h1', h2', h3'⟩ :=
    exists_threshold_ratio (hrow R) (hh R) e hc hmono
  refine ⟨⟨j, q, hq, h1, h2, fun r hr => ?_⟩, j', q', hq', h1', h2', fun r hr => ?_⟩
  · rw [hs, hs]
    exact mul_le_mul_of_nonneg_left (h3 r hr) (Nat.cast_nonneg _)
  · rw [hs, hs]
    exact mul_le_mul_of_nonneg_left (h3' r hr) (Nat.cast_nonneg _)

end CertifiedDecisions

end PricedGrammars

end LowerCornerAttained
