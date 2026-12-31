/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.ComputableExpectedCharge

/-!
# The read-off of a presented law at a terminal production, and a modulus for the expected charge

On a computable presentation of a family of skeletons, at a charge and a law whose rows are
computable rows, the exact read-off of the law at a terminal production `e` of a rule `R` is
`Q(e|R)·γ(e)/Γ̄^γ_Q(R)`: a computable fraction over the expected charge. Since the expected charge
is lower semicomputable, this read-off is upper semicomputable, uniformly in the parameter and the
rule. A computable modulus for the partial sums of the expected charge makes the expected charge
computable, and with it the read-off at every terminal production; conversely, where the term
`Q(e|R)·γ(e)` is positive at every parameter and rule, a computable read-off at a terminal
production makes the expected charge computable.

## Main results

* `ComputablePresentation.isUpperSemicomputable_chartInv_of_isTerminal` — at a terminal
  production chosen at every parameter and rule, at a computable position, the read-off is upper
  semicomputable. No positivity and no finiteness is assumed.
* `ComputablePresentation.isComputable_expectedCharge_of_modulus` — a computable modulus for the
  partial sums `Σ_{j < N} M_Q^j d^γ_Q` makes the expected charge computable.
* `ComputablePresentation.isComputable_chartInv_of_modulus` — under the same modulus, the read-off
  at the chosen terminal productions is computable.
* `ComputablePresentation.isComputable_expectedCharge_of_isComputable_chartInv` — where every term
  `Q(e|R)·γ(e)` at the chosen terminal productions is positive, a computable read-off there makes
  the expected charge computable.

## Modeling decisions

* **The read-off** is the library's exact read-off `CountableSkeleton.chartInv` of a law at its
  own expected charge, read at one terminal production of every rule; the production is a
  function of the parameter and the rule, and its position in the rule's list of reference lists
  is computable.
* **The modulus** is a computable function `N` of the parameter, the rule and a precision `k`
  such that the expected charge is at most the partial sum of its series up to `N` plus
  `2^{-k}`. The partial sums are those of
  `CountableSkeleton.ComputablePresentation.exists_computable_expectedCharge_partialSum`.

## Scope

* The read-off at a production with references, `Q(p|R)·Γ̄(p)/Γ̄(R)`, is a ratio of two lower
  semicomputable quantities and is not treated here.
* That a computable expected charge of finite value has a computable modulus for its partial sums
  is not proved here.

## Tags

computable presentation, read-off, expected charge, upper semicomputable, computable real, modulus
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- At a terminal production the exact read-off is the term `Q(e|R)·γ(e)` times the inverse of
the expected charge. -/
theorem chartInv_eq_mul_inv_of_isTerminal {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {R : V} {e : G.Production R}
    (he : G.IsTerminal e) :
    G.chartInv γ Q R e = Q.rows R e * γ R e * (G.expectedCharge γ Q.rows R)⁻¹ := by
  rw [chartInv_apply, prodChargeAtExpected, prodCharge_of_isTerminal _ _ he, div_eq_mul_inv]
  rfl

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0}

/-- The terms `Q(e|R)·γ(e)` at productions chosen at a computable position, for a charge and a law
whose rows are computable rows of a computable presentation, are named by a computable family of
fraction codes. -/
theorem exists_computable_term (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows) {e : ∀ a R, (G a).Production R}
    (he : Computable₂ fun a R ↦ (P.prodEquiv a R (e a R) : ℕ)) :
    ∃ t : α × V → FracCode, Computable t ∧ (∀ q, t q ≠ none) ∧
      ∀ q, ENNReal.ofFracCode (t q) = (Q q.1).rows q.2 (e q.1 q.2) * γ q.1 q.2 (e q.1 q.2) := by
  obtain ⟨cγ, hcγ, hγ⟩ := hγ
  obtain ⟨cQ, hcQ, hQ⟩ := hQ
  have hpos : Computable fun q : α × V ↦ (q.2, (P.prodEquiv q.1 q.2 (e q.1 q.2) : ℕ)) :=
    Computable.snd.pair (he.comp Computable.fst Computable.snd)
  refine ⟨fun q ↦ FracCode.mul (cQ q.1 (q.2, P.prodEquiv q.1 q.2 (e q.1 q.2)))
    (cγ q.1 (q.2, P.prodEquiv q.1 q.2 (e q.1 q.2))),
    FracCode.primrec₂_mul.to_comp.comp (hcQ.comp Computable.fst hpos)
      (hcγ.comp Computable.fst hpos), fun q h ↦ ?_, fun q ↦ ?_⟩
  · have h1 := congrArg ENNReal.ofFracCode h
    rw [ENNReal.ofFracCode_mul, ← hQ, ← hγ, ENNReal.ofFracCode_none] at h1
    exact ENNReal.mul_ne_top (((Q q.1).productionLaw q.2).apply_ne_top _) ENNReal.coe_ne_top h1
  · rw [ENNReal.ofFracCode_mul, ← hQ, ← hγ]

/-- **The read-off at a terminal production is upper semicomputable**: on a computable
presentation, at a charge and a law whose rows are computable rows, the exact read-off of the law
at a terminal production chosen at every parameter and rule, at a computable position, is upper
semicomputable, uniformly in the parameter and the rule. -/
theorem isUpperSemicomputable_chartInv_of_isTerminal (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows) {e : ∀ a R, (G a).Production R}
    (he : Computable₂ fun a R ↦ (P.prodEquiv a R (e a R) : ℕ))
    (hterm : ∀ a R, (G a).IsTerminal (e a R)) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (G q.1).chartInv (γ q.1) (Q q.1) q.2 (e q.1 q.2) := by
  obtain ⟨t, ht, hfin, hval⟩ := P.exists_computable_term hγ hQ he
  have hy := (P.isLowerSemicomputable_expectedCharge hγ
    (Q := fun a ↦ (Q a).rows) hQ).inv.ofFracCode_mul ht hfin
  convert hy using 2 with q
  rw [hval, chartInv_eq_mul_inv_of_isTerminal _ _ (hterm q.1 q.2)]

/-- **A computable modulus makes the expected charge computable**: on a computable presentation,
at a charge and a row function that are computable rows, if a computable `N` bounds the expected
charge by the partial sum of its series up to `N(a, R, k)` plus `2^{-k}` at every parameter, rule
and precision `k`, the expected charge is computable, uniformly in the parameter and the rule. -/
theorem isComputable_expectedCharge_of_modulus (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q)
    {N : α × V → ℕ → ℕ} (hN : Computable₂ N)
    (hmod : ∀ q k, (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 ≤
      (∑ j ∈ Finset.range (N q k),
        (G q.1).meanMatrix (Q q.1) ^ j • (G q.1).chargePerNode (γ q.1) (Q q.1)) q.2 + 2⁻¹ ^ k) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_expectedCharge_partialSum hγ hQ
  refine ⟨P.isLowerSemicomputable_expectedCharge hγ hQ, fun q k ↦ FracCode.add
    (c q.1 (N q k, q.2)) (FracCode.pow (some (1, 1)) k), ?_, fun q ↦ ?_⟩
  · exact FracCode.primrec₂_add.to_comp.comp
      (hc.comp (Computable.fst.comp Computable.fst)
        ((hN.comp Computable.fst Computable.snd).pair (Computable.snd.comp Computable.fst)))
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) Computable.snd)
  · simp only [ENNReal.ofFracCode_add, hval, ENNReal.ofFracCode_pow_half]
    refine le_antisymm (le_iInf (hmod q)) (ENNReal.le_of_forall_le_add_inv_two_pow fun k ↦ ?_)
    refine (iInf_le _ k).trans (add_le_add_left ?_ _)
    rw [Finset.sum_apply, expectedCharge_apply]
    exact ENNReal.sum_le_tsum _

/-- **Under a computable modulus the read-off at a terminal production is computable**: on a
computable presentation, at a charge and a law whose rows are computable rows, with a computable
modulus for the partial sums of the expected charge, the exact read-off at a terminal production
chosen at every parameter and rule, at a computable position, is computable. -/
theorem isComputable_chartInv_of_modulus (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows) {e : ∀ a R, (G a).Production R}
    (he : Computable₂ fun a R ↦ (P.prodEquiv a R (e a R) : ℕ))
    (hterm : ∀ a R, (G a).IsTerminal (e a R)) {N : α × V → ℕ → ℕ} (hN : Computable₂ N)
    (hmod : ∀ q k, (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2 ≤
      (∑ j ∈ Finset.range (N q k), (G q.1).meanMatrix (Q q.1).rows ^ j •
        (G q.1).chargePerNode (γ q.1) (Q q.1).rows) q.2 + 2⁻¹ ^ k) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chartInv (γ q.1) (Q q.1) q.2 (e q.1 q.2) := by
  obtain ⟨t, ht, hfin, hval⟩ := P.exists_computable_term hγ hQ he
  have hy := (P.isComputable_expectedCharge_of_modulus hγ (Q := fun a ↦ (Q a).rows) hQ hN
    hmod).inv.ofFracCode_mul ht hfin
  convert hy using 2 with q
  rw [hval, chartInv_eq_mul_inv_of_isTerminal _ _ (hterm q.1 q.2)]

/-- **A computable read-off at a terminal production makes the expected charge computable**: on a
computable presentation, at a charge and a law whose rows are computable rows, if the term
`Q(e|R)·γ(e)` is positive at a terminal production `e` chosen at every parameter and rule, at a
computable position, and the read-off there is computable, then the expected charge is
computable. -/
theorem isComputable_expectedCharge_of_isComputable_chartInv (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows) {e : ∀ a R, (G a).Production R}
    (he : Computable₂ fun a R ↦ (P.prodEquiv a R (e a R) : ℕ))
    (hterm : ∀ a R, (G a).IsTerminal (e a R))
    (hpos : ∀ a R, (Q a).rows R (e a R) * γ a R (e a R) ≠ 0)
    (hc : ENNReal.IsComputable fun q : α × V ↦ (G q.1).chartInv (γ q.1) (Q q.1) q.2 (e q.1 q.2)) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2 := by
  obtain ⟨t, ht, hfin, hval⟩ := P.exists_computable_term hγ hQ he
  have hy := hc.inv.ofFracCode_mul ht hfin
  convert hy using 2 with q
  have h0 : ENNReal.ofFracCode (t q) ≠ 0 := by rw [hval]; exact hpos q.1 q.2
  have htop : ENNReal.ofFracCode (t q) ≠ ⊤ := fun h ↦ hfin q (ENNReal.ofFracCode_eq_top_iff.1 h)
  rw [chartInv_eq_mul_inv_of_isTerminal _ _ (hterm q.1 q.2), ← hval,
    ENNReal.mul_inv (Or.inl h0) (Or.inl htop), inv_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul]

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
