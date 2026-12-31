/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# Row moments of a priced law

The pricing output at a vector `x` is `P_x(p|R) = m_p·x(R)/γ_x(p)`, so every row moment of a priced
law is `x(R)` times a share average, `Σ_p P_x(p|R)·h(p) = x(R)·Σ_p m_p·h(p)/γ_x(p)`, read at one
rule. At a positive charge and `x` finite at every rule, with the production charge at least its
references' share, `γ_x(p) ≥ c_p(S)·x(S)` and `γ_x(p) ≥ |p|·inf_S x(S)`, the moments of the number
of references of the priced law are bounded by the shares':
`Σ_p P_x(p|R)·c_p(S)² ≤ (x(R)/x(S))·Σ_p m_p·c_p(S)` and
`Σ_p P_x(p|R)·|p|·h(p) ≤ (x(R)/inf_S x(S))·Σ_p m_p·h(p)`. Conversely, at bounded charges, on
finitely many rules and with `x` positive at `R`, `γ_x(p) ≤ γ_max + |p|·sup_S x(S)` bounds the
shares' moments by the priced law's: a finite priced second moment of the number of references gives
a finite share-average number of references, and a finite priced `x log x` moment a finite
share-average logarithmic number of references. With finitely many rules and a positive charge,
every pricing output at a solved charge of share scale at most one has finite expected size and
finishes.

## Main results

* `CountableSkeleton.tsum_pricingOutput_mul` — on every countable skeleton, at every vector `x`,
  shares `m`, charge and `h ≥ 0`: `Σ_p P_x(p|R)·h(p) = x(R)·Σ_p m_p·h(p)/γ_x(p)`; no hypothesis.
* `CountableSkeleton.pricingOutput_mul_mult_le`, `CountableSkeleton.pricingOutput_mul_refCount_le`
  — a positive charge at the production and `x` finite at every rule:
  `P_x(p|R)·c_p(S) ≤ m_p·x(R)/x(S)` and `P_x(p|R)·|p| ≤ m_p·x(R)/inf_S x(S)`.
* `CountableSkeleton.tsum_pricingOutput_mul_mult_sq_le`,
  `CountableSkeleton.tsum_pricingOutput_mul_refCount_mul_le`,
  `CountableSkeleton.tsum_pricingOutput_mul_refCount_sq_le`,
  `CountableSkeleton.tsum_pricingOutput_mul_refCount_mul_log_le` — a charge positive on every
  production and `x` finite at every rule, on every countable skeleton: the moments of the number of
  references of `P_x` (second moments of the references and of the number of references, and the
  `x log x` moment `Σ_p P_x(p|R)·|p|·log(1 + |p|)`) are bounded by the shares'.
* `CountableSkeleton.tsum_mul_le_pricingOutput_moments` — a positive charge, `x` finite at every
  rule and positive at `R`:
  `Σ_p m_p·h(p) ≤ (γ_max·Σ_p P_x(p|R)·h(p) + sup_S x(S)·Σ_p P_x(p|R)·|p|·h(p))/x(R)`.
* `CountableSkeleton.tsum_mul_refCount_ne_top_of_pricingOutput`,
  `CountableSkeleton.tsum_mul_log_ne_top_of_pricingOutput` — finitely many rules, bounded charges,
  a positive charge, `x` finite and positive: a finite priced second moment of the number of
  references gives a finite share-average number of references; a finite priced `x log x` moment
  gives a finite share-average logarithmic number of references.
* `CountableSkeleton.IsSolvedCharge.hasFiniteExpectedSize_pricingOutput_of_finite`,
  `CountableSkeleton.hasFiniteExpectedSize_pricingOutput_chargedLfp_of_finite`,
  `CountableSkeleton.meanMatrix_chargedLfp_ne_top` — finitely many rules, a positive charge: the
  pricing output at a solved charge of share scale at most one has finite expected size; under the
  positive rule floor (RF) at a share profile of a productive skeleton, so does the output at `Γ̄`,
  and its mean matrix is finite (the last on every countable skeleton, at any charge).
* `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_finite`,
  `CountableSkeleton.isFinishing_pricingOutput_chargedLfp_of_finite` — the same
  hypotheses: the pricing output finishes from every rule.

## Modeling decisions

* **Moments in `[0, ∞]`.** Every moment is a series in `ℝ≥0∞`, so it is defined with no
  summability hypothesis, and "finite" is `≠ ⊤`. The logarithmic number of references is
  `ENNReal.ofReal (log (1 + |p|))`.
* **Any vector.** The moment identity and the bounds by the shares hold at every vector `x` (finite
  where stated), not only at a fixed point; at a fixed point the left sides are moments of a
  probability row. The bounds read `inf_S x(S)` and `sup_S x(S)`, which on finitely many rules are
  the least and the largest value of `x`.
* **Bounded charges** enter through `CountableSkeleton.maxCharge`, `γ_max = sup_p γ(p)`.

## Scope

* The bounds by the shares are one-sided; the converse bounds need bounded charges and a finite
  `sup_S x(S)` (finitely many rules), and the witness that bounded charges cannot be dropped from
  the logarithmic one is `CountableSkeleton.FiniteRuleWitness.powerSkeletonFromTwo`
  (`CountableSkeleton.FiniteRuleWitness.tsum_lawFamily_cubeLaw_mul_log_eq_top`).
* Finite expected size and finishing are proved at a solved charge of share scale at most one with
  finitely many rules (and at the least fixed point under (RF)); with infinitely many rules neither
  is claimed.

## Tags

countable skeleton, pricing output, row moments, number of references, share average, finite
expected size
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### Every row moment is a share average -/

/-- **Every row moment of a priced law is `x(R)` times a share average**:
`Σ_p P_x(p|R)·h(p) = x(R)·Σ_p m_p·h(p)/γ_x(p)`, at every vector, shares and charge. -/
theorem tsum_pricingOutput_mul (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (h : G.Production R → ℝ≥0∞) :
    ∑' p, G.pricingOutput γ m x R p * h p = x R * ∑' p, m R p * h p / G.prodCharge γ x p := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [pricingOutput_apply, div_eq_mul_inv]
  ring

/-! ### Bounds by the shares -/

/-- A lower bound `k·t ≤ γ_x(p)` bounds `P_x(p|R)·k ≤ m_p·x(R)/t`, at a positive charge at the
production and `x` finite at every rule. -/
theorem pricingOutput_mul_le_of_mul_le {R : V} {p : G.Production R} {k t : ℝ≥0∞}
    (hγ : 0 < γ R p) (hfin : ∀ S, x S ≠ ⊤) (h : k * t ≤ G.prodCharge γ x p) :
    G.pricingOutput γ m x R p * k ≤ m R p * x R / t := by
  have h0 := (prodCharge_pos x hγ).ne'
  have htop := prodCharge_ne_top γ hfin p
  rw [pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  gcongr
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ⊤ with rfl | httop
  · have hk : k = 0 := by
      by_contra hk
      rw [ENNReal.mul_top hk] at h
      exact htop (top_le_iff.mp h)
    simp [hk]
  have hk : k ≤ G.prodCharge γ x p / t := (ENNReal.le_div_iff_mul_le (Or.inl ht0)
    (Or.inl httop)).mpr h
  calc (G.prodCharge γ x p)⁻¹ * k ≤ (G.prodCharge γ x p)⁻¹ * (G.prodCharge γ x p / t) := by
        gcongr
    _ = t⁻¹ := by rw [div_eq_mul_inv, ENNReal.inv_mul_cancel_left h0 htop]

/-- A reference's share of the production charge: `c_p(S)·x(S) ≤ γ_x(p)`. -/
theorem mult_mul_le_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) (S : V) : (G.mult R p S : ℝ≥0∞) * x S ≤ G.prodCharge γ x p := by
  rw [prodCharge_eq_tsum]
  exact (ENNReal.le_tsum (f := fun S => (G.mult R p S : ℝ≥0∞) * x S) S).trans le_add_self

/-- The references' share of the production charge: `|p|·inf_S x(S) ≤ γ_x(p)`. -/
theorem refCount_mul_iInf_le_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) : (G.refCount p : ℝ≥0∞) * ⨅ S, x S ≤ G.prodCharge γ x p := by
  rw [refCount, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul, prodCharge]
  refine le_trans ?_ le_add_self
  gcongr with S
  exact iInf_le _ S

/-- **A priced reference moment is bounded by the share**: `P_x(p|R)·c_p(S) ≤ m_p·x(R)/x(S)`, at a
positive charge at the production and `x` finite at every rule. -/
theorem pricingOutput_mul_mult_le {R : V} {p : G.Production R} (hγ : 0 < γ R p)
    (hfin : ∀ S, x S ≠ ⊤) (S : V) :
    G.pricingOutput γ m x R p * G.mult R p S ≤ m R p * x R / x S :=
  pricingOutput_mul_le_of_mul_le hγ hfin (mult_mul_le_prodCharge γ x p S)

/-- **A priced number of references is bounded by the share**: `P_x(p|R)·|p| ≤ m_p·x(R)/inf_S x(S)`,
at a positive charge at the production and `x` finite at every rule. -/
theorem pricingOutput_mul_refCount_le {R : V} {p : G.Production R} (hγ : 0 < γ R p)
    (hfin : ∀ S, x S ≠ ⊤) :
    G.pricingOutput γ m x R p * G.refCount p ≤ m R p * x R / ⨅ S, x S :=
  pricingOutput_mul_le_of_mul_le hγ hfin (refCount_mul_iInf_le_prodCharge γ x p)

/-- **The priced second moment of the references to `S` is bounded by the shares' first**:
`Σ_p P_x(p|R)·c_p(S)² ≤ (x(R)/x(S))·Σ_p m_p·c_p(S)`, at a charge positive on every production and
`x` finite at every rule. -/
theorem tsum_pricingOutput_mul_mult_sq_le (hγ : G.IsPositiveCharge γ) (hfin : ∀ S, x S ≠ ⊤)
    (R S : V) :
    ∑' p, G.pricingOutput γ m x R p * (G.mult R p S : ℝ≥0∞) ^ 2 ≤
      x R / x S * ∑' p, m R p * G.mult R p S := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc G.pricingOutput γ m x R p * (G.mult R p S : ℝ≥0∞) ^ 2
      = G.pricingOutput γ m x R p * G.mult R p S * G.mult R p S := by ring
    _ ≤ m R p * x R / x S * G.mult R p S := by
        gcongr; exact pricingOutput_mul_mult_le (hγ R p) hfin S
    _ = x R / x S * (m R p * G.mult R p S) := by simp only [div_eq_mul_inv]; ring

/-- **The priced moments weighted by the number of references are bounded by the shares'**: for
every `h ≥ 0`, `Σ_p P_x(p|R)·|p|·h(p) ≤ (x(R)/inf_S x(S))·Σ_p m_p·h(p)`, at a charge positive on
every production and `x` finite at every rule. -/
theorem tsum_pricingOutput_mul_refCount_mul_le (hγ : G.IsPositiveCharge γ) (hfin : ∀ S, x S ≠ ⊤)
    (R : V) (h : G.Production R → ℝ≥0∞) :
    ∑' p, G.pricingOutput γ m x R p * G.refCount p * h p ≤
      x R / (⨅ S, x S) * ∑' p, m R p * h p := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc G.pricingOutput γ m x R p * G.refCount p * h p ≤ m R p * x R / (⨅ S, x S) * h p := by
        gcongr; exact pricingOutput_mul_refCount_le (hγ R p) hfin
    _ = x R / (⨅ S, x S) * (m R p * h p) := by simp only [div_eq_mul_inv]; ring

/-- **The priced second moment of the number of references is bounded by the shares' mean number of
references**: `Σ_p P_x(p|R)·|p|² ≤ (x(R)/inf_S x(S))·Σ_p m_p·|p|`, at a charge positive on every
production and `x` finite at every rule. -/
theorem tsum_pricingOutput_mul_refCount_sq_le (hγ : G.IsPositiveCharge γ) (hfin : ∀ S, x S ≠ ⊤)
    (R : V) :
    ∑' p, G.pricingOutput γ m x R p * (G.refCount p : ℝ≥0∞) ^ 2 ≤
      x R / (⨅ S, x S) * ∑' p, m R p * G.refCount p := by
  simpa only [sq, mul_assoc] using
    tsum_pricingOutput_mul_refCount_mul_le (m := m) hγ hfin R fun p => (G.refCount p : ℝ≥0∞)

/-- **The priced `x log x` moment of the number of references is bounded by the shares' mean
logarithmic number of references**:
`Σ_p P_x(p|R)·|p|·log(1 + |p|) ≤ (x(R)/inf_S x(S))·Σ_p m_p·log(1 + |p|)`, at a charge
positive on every production and `x` finite at every rule. -/
theorem tsum_pricingOutput_mul_refCount_mul_log_le (hγ : G.IsPositiveCharge γ)
    (hfin : ∀ S, x S ≠ ⊤) (R : V) :
    ∑' p, G.pricingOutput γ m x R p * G.refCount p *
        ENNReal.ofReal (Real.log (1 + G.refCount p)) ≤
      x R / (⨅ S, x S) * ∑' p, m R p * ENNReal.ofReal (Real.log (1 + G.refCount p)) :=
  tsum_pricingOutput_mul_refCount_mul_le hγ hfin R _

/-! ### Bounds by the priced law, at bounded charges -/

/-- The production charge is at most `γ_max + |p|·sup_S x(S)`. -/
theorem prodCharge_le_maxCharge_add (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ x p ≤ G.maxCharge γ + G.refCount p * ⨆ S, x S := by
  rw [prodCharge, refCount, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  gcongr with S
  · exact le_maxCharge γ R p
  · exact le_iSup _ S

/-- **The shares' moments are bounded by the priced law's**: for every `h ≥ 0`,
`Σ_p m_p·h(p) ≤ (γ_max·Σ_p P_x(p|R)·h(p) + sup_S x(S)·Σ_p P_x(p|R)·|p|·h(p))/x(R)`, at a charge
positive on every production, `x` finite at every rule and positive at `R`. -/
theorem tsum_mul_le_pricingOutput_moments (hγ : G.IsPositiveCharge γ) (hfin : ∀ S, x S ≠ ⊤)
    {R : V} (hR : x R ≠ 0) (h : G.Production R → ℝ≥0∞) :
    ∑' p, m R p * h p ≤
      (G.maxCharge γ * ∑' p, G.pricingOutput γ m x R p * h p +
        (⨆ S, x S) * ∑' p, G.pricingOutput γ m x R p * G.refCount p * h p) / x R := by
  have hshare : ∀ p : G.Production R,
      m R p = G.pricingOutput γ m x R p * G.prodCharge γ x p / x R := fun p => by
    rw [pricingOutput_apply, ENNReal.div_mul_cancel (prodCharge_pos x (hγ R p)).ne'
      (prodCharge_ne_top γ hfin p), ENNReal.mul_div_cancel_right hR (hfin R)]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [hshare p, div_eq_mul_inv]
  calc G.pricingOutput γ m x R p * G.prodCharge γ x p * (x R)⁻¹ * h p
      ≤ G.pricingOutput γ m x R p * (G.maxCharge γ + G.refCount p * ⨆ S, x S) * (x R)⁻¹ * h p := by
        gcongr; exact prodCharge_le_maxCharge_add γ x p
    _ = _ := by ring

/-- On finitely many rules the largest value of a vector finite at every rule is finite. -/
theorem iSup_ne_top_of_finite [Finite V] (hfin : ∀ S, x S ≠ ⊤) : ⨆ S, x S ≠ ⊤ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [iSup_of_empty]
    exact ENNReal.zero_ne_top
  · obtain ⟨S, hS⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← hS]
    exact hfin S

/-- **A finite priced second moment gives a finite share-average number of references** at bounded
charges, on finitely many rules: at a charge positive on every production and `x` finite at every
rule and positive at `R`, `Σ_p P_x(p|R)·|p|² < ∞` gives `Σ_p m_p·|p| < ∞`. -/
theorem tsum_mul_refCount_ne_top_of_pricingOutput [Finite V] (hγ : G.IsPositiveCharge γ)
    (hb : G.IsBoundedCharge γ) (hfin : ∀ S, x S ≠ ⊤) {R : V} (hR : x R ≠ 0)
    (h2 : ∑' p, G.pricingOutput γ m x R p * (G.refCount p : ℝ≥0∞) ^ 2 ≠ ⊤) :
    ∑' p, m R p * G.refCount p ≠ ⊤ := by
  have h1 : ∑' p, G.pricingOutput γ m x R p * G.refCount p ≠ ⊤ := by
    refine ne_top_of_le_ne_top h2 (ENNReal.tsum_le_tsum fun p => ?_)
    gcongr
    rcases Nat.eq_zero_or_pos (G.refCount p) with h0 | h0
    · simp [h0]
    · rw [sq]
      exact le_mul_of_one_le_left' (Nat.one_le_cast.mpr h0)
  refine ne_top_of_le_ne_top ?_ (tsum_mul_le_pricingOutput_moments hγ hfin hR _)
  refine ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    ((isBoundedCharge_iff_maxCharge_ne_top γ).mp hb) h1, ENNReal.mul_ne_top
    (iSup_ne_top_of_finite hfin) ?_⟩) hR
  simpa only [sq, mul_assoc] using h2

/-- **A finite priced `x log x` moment gives a finite share-average logarithmic number of
references** at bounded
charges, on finitely many rules: at a charge positive on every production and `x` finite at every
rule and positive at `R`, `Σ_p P_x(p|R)·|p|·log(1 + |p|) < ∞` gives
`Σ_p m_p·log(1 + |p|) < ∞`. -/
theorem tsum_mul_log_ne_top_of_pricingOutput [Finite V] (hγ : G.IsPositiveCharge γ)
    (hb : G.IsBoundedCharge γ) (hfin : ∀ S, x S ≠ ⊤) {R : V} (hR : x R ≠ 0)
    (hlog : ∑' p, G.pricingOutput γ m x R p * G.refCount p *
      ENNReal.ofReal (Real.log (1 + G.refCount p)) ≠ ⊤) :
    ∑' p, m R p * ENNReal.ofReal (Real.log (1 + G.refCount p)) ≠ ⊤ := by
  have h1 : ∑' p, G.pricingOutput γ m x R p * ENNReal.ofReal (Real.log (1 + G.refCount p)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hlog (ENNReal.tsum_le_tsum fun p => ?_)
    rw [mul_assoc]
    gcongr
    rcases Nat.eq_zero_or_pos (G.refCount p) with h0 | h0
    · simp [h0]
    · exact le_mul_of_one_le_left' (Nat.one_le_cast.mpr h0)
  refine ne_top_of_le_ne_top ?_ (tsum_mul_le_pricingOutput_moments hγ hfin hR _)
  exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    ((isBoundedCharge_iff_maxCharge_ne_top γ).mp hb) h1, ENNReal.mul_ne_top
    (iSup_ne_top_of_finite hfin) hlog⟩) hR

/-! ### Finitely many rules: finite expected size -/

/-- **The output at a solved charge has finite expected size** with finitely many rules: at a
charge positive on every production and share scale at most one at every rule. -/
theorem IsSolvedCharge.hasFiniteExpectedSize_pricingOutput_of_finite [Finite V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) : G.HasFiniteExpectedSize (G.pricingOutput γ m x) := by
  classical
  have := Fintype.ofFinite V
  intro R
  have hsum := Matrix.summable_pow_apply_of_realRadius_lt_one (hx.realRadius_lt_one hγ hms)
  rw [expectedSize, NonnegKernel.potential_eq_neumannSolve (d := 1)
    (hx.meanMatrix_ne_top_of_shareScale_le_one hms) (fun _ => ENNReal.one_ne_top) hsum]
  exact ENNReal.ofReal_ne_top

/-- **The output of a profile has finite expected size** with finitely many rules, under the
positive rule floor (RF) at a share profile on a productive skeleton, at a charge positive on every
production. -/
theorem hasFiniteExpectedSize_pricingOutput_chargedLfp_of_finite [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hrf : G.HasPositiveRuleFloor γ m) :
    G.HasFiniteExpectedSize (G.pricingOutput γ m (G.chargedLfp γ m)) :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).hasFiniteExpectedSize_pricingOutput_of_finite hγ
    fun R => (hm.2 R).le

/-- **The output at a solved charge finishes** with finitely many rules: at a charge positive on
every production and share scale at most one at every rule, from every rule. -/
theorem IsSolvedCharge.isFinishing_pricingOutput_of_finite [Finite V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) : G.IsFinishing (G.pricingOutput γ m x) :=
  isFinishing_of_hasFiniteExpectedSize hx.pricedLaw
    (hx.hasFiniteExpectedSize_pricingOutput_of_finite hγ hms)

/-- **The output of a profile finishes** with finitely many rules, under the positive rule floor
(RF) at a share profile on a productive skeleton, at a charge positive on every production. -/
theorem isFinishing_pricingOutput_chargedLfp_of_finite [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hrf : G.HasPositiveRuleFloor γ m) :
    G.IsFinishing (G.pricingOutput γ m (G.chargedLfp γ m)) :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).isFinishing_pricingOutput_of_finite hγ
    fun R => (hm.2 R).le

/-- **The mean matrix of a profile's output is finite** under the positive rule floor (RF) at a
share profile on a productive skeleton. -/
theorem meanMatrix_chargedLfp_ne_top (hG : G.Productive) (hm : G.IsShareProfile m)
    (hrf : G.HasPositiveRuleFloor γ m) (R S : V) :
    G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S ≠ ⊤ :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).meanMatrix_ne_top_of_shareScale_le_one
    (fun R => (hm.2 R).le) R S

end CountableSkeleton

end PricedGrammars

end
