/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.ShareSlice
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Mixing and assembling share vectors

Share vectors are closed under finite convex combination and under per-rule assembly (choosing, at
every rule, the row of one member of a finite family). Because every share vector prices safely at
an admissible charge, on either arm, every such mixture or assembly prices safely too; mixing the
charge together with the shares is safe as well. A mixture with positive weights of closed share
vectors prices through its mask when the support of the mixture is productive on the priced
skeleton. The share-proportional identity reads a share row as the apportionment
`m_p / n_R = P(p|R)·Γ̄(p)/Γ̄(R)` of a rule's solved charge among its productions, and mixing shares
mixes these apportionments exactly.

## Main results

* `Skeleton.isShareVector_convexSum`, `Skeleton.isClosedShare_convexSum` — finite
  convex combinations.
* `Skeleton.isShareVector_rowAssembly` — per-rule assembly.
* `Skeleton.shareMixing_safe` — the four mixing clauses (finite mixture, assembly, closed
  mixture through the mask, joint mixing of charge and shares).
* `Skeleton.shareApportionment` — the apportionment identity, its sum-to-one form, and
  its linearity along a two-point share mixture.

## Modeling decisions

* **Pricing coordinates.** Every mixture is taken in share coordinates; drawn rows appear only as
  the output of the pricing at the mixed shares.
* **The arm is a Boolean.** All statements are on the priced skeleton `cutIf cut` (the cut
  skeleton when `cut` holds, `G` otherwise); the drawn rows `drawnChart cut γ m` are its pricing
  output at the shares, read on the productions of `G`.

## Scope

* Only the facts named above. That mixing drawn rows (rather than shares) is unsafe is shown by a
  concrete witness (`ShareMixingWitness.mixing_witness`).
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- A finite convex combination of strictly positive families is strictly positive. -/
theorem convexSum_pos (G : Skeleton V) {n : ℕ} {t : Fin n → ℝ} {m : Fin n → G.ProdFun}
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1) (hm : ∀ i R p, 0 < m i R p) (R : V) (p : G.Production
        R) :
    0 < ∑ i, t i * m i R p := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < t j := by
    by_contra h
    push Not at h
    have : ∑ i, t i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  calc 0 < t j * m j R p := mul_pos hj (hm j R p)
    _ ≤ ∑ i, t i * m i R p :=
      Finset.single_le_sum (f := fun i => t i * m i R p)
        (fun i _ => mul_nonneg (ht i) (hm i R p).le) (Finset.mem_univ j)

/-- A finite combination, with weights summing to one, of share-normalized families is
share-normalized. -/
theorem isShareNormalized_sum_mul (G : Skeleton V) {n : ℕ} {t : Fin n → ℝ}
    {m : Fin n → G.ProdFun} (hsum : ∑ i, t i = 1) (hm : ∀ i, G.IsShareNormalized (m i)) :
    G.IsShareNormalized (fun R p => ∑ i, t i * m i R p) := by
  intro R
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hm _ R, ← Finset.sum_mul, hsum, one_mul]

/-- **Finite convex combinations of share vectors are share vectors.** -/
theorem isShareVector_convexSum (G : Skeleton V) {n : ℕ} {t : Fin n → ℝ}
    {m : Fin n → G.ProdFun} (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1)
    (hm : ∀ i, G.IsShareVector (m i)) :
    G.IsShareVector (fun R p => ∑ i, t i * m i R p) :=
  ⟨G.convexSum_pos ht hsum fun i => (hm i).1, G.isShareNormalized_sum_mul hsum fun i => (hm i).2⟩

/-- **Finite convex combinations of closed share vectors are closed share vectors.** -/
theorem isClosedShare_convexSum (G : Skeleton V) {n : ℕ} {t : Fin n → ℝ}
    {m : Fin n → G.ProdFun} (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1)
    (hm : ∀ i, G.IsClosedShare (m i)) :
    G.IsClosedShare (fun R p => ∑ i, t i * m i R p) :=
  ⟨fun R p => Finset.sum_nonneg fun i _ => mul_nonneg (ht i) ((hm i).1 R p),
    G.isShareNormalized_sum_mul hsum fun i => (hm i).2⟩

/-- **Per-rule assembly of share rows is a share vector**: taking, at every rule `R`, the row of
the member `a R` of a family of share vectors. -/
theorem isShareVector_rowAssembly (G : Skeleton V) {n : ℕ} {m : Fin n → G.ProdFun}
    (a : V → Fin n) (hm : ∀ i, G.IsShareVector (m i)) :
    G.IsShareVector (fun R p => m (a R) R p) :=
  ⟨fun R p => (hm (a R)).1 R p, fun R => (hm (a R)).2 R⟩

variable [DecidableEq V]

/-- **Share mixing and assembly are safe.** At an admissible charge, on either arm:
1. every finite convex combination of share vectors is a share vector and prices safely;
2. every per-rule assembly of share rows is a share vector and prices safely;
3. a mixture with positive weights of closed share vectors prices by its mask when the support of
   the mixture is productive on the priced skeleton;
4. mixing a second positive charge together with a second share vector along the segment prices
   safely. -/
theorem shareMixing_safe (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ (n : ℕ) (t : Fin n → ℝ) (m : Fin n → G.ProdFun), (∀ i, 0 ≤ t i) → ∑ i, t i = 1 →
      (∀ i, G.IsShareVector (m i)) →
      G.IsShareVector (fun R p => ∑ i, t i * m i R p) ∧
        ((G.cutIf cut).IsNonnegFixedPoint γ (fun R p => ∑ i, t i * m i R p)
            ((G.cutIf cut).chargedLfp γ (fun R p => ∑ i, t i * m i R p)) ∧
          G.IsProperLaw (G.drawnChart cut γ (fun R p => ∑ i, t i * m i R p)) ∧
          G.IsPositiveLaw (G.drawnChart cut γ (fun R p => ∑ i, t i * m i R p)) ∧
          G.IsSubcriticalLaw (G.drawnChart cut γ (fun R p => ∑ i, t i * m i R p)))) ∧
    (∀ (n : ℕ) (m : Fin n → G.ProdFun) (a : V → Fin n), (∀ i, G.IsShareVector (m i)) →
      G.IsShareVector (fun R p => m (a R) R p) ∧
        ((G.cutIf cut).IsNonnegFixedPoint γ (fun R p => m (a R) R p)
            ((G.cutIf cut).chargedLfp γ (fun R p => m (a R) R p)) ∧
          G.IsProperLaw (G.drawnChart cut γ (fun R p => m (a R) R p)) ∧
          G.IsPositiveLaw (G.drawnChart cut γ (fun R p => m (a R) R p)) ∧
          G.IsSubcriticalLaw (G.drawnChart cut γ (fun R p => m (a R) R p)))) ∧
    (∀ (n : ℕ) (t : Fin n → ℝ) (m : Fin n → G.ProdFun) (ht : ∀ i, 0 < t i)
      (hsum : ∑ i, t i = 1) (hm : ∀ i, G.IsClosedShare (m i)),
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
          (G.isClosedShare_convexSum (fun i => (ht i).le) hsum
            hm).2.isKeptSet_supportMask)).Productive →
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
          (G.isClosedShare_convexSum (fun i => (ht i).le) hsum
            hm).2.isKeptSet_supportMask)).Productive ∧
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
          (G.isClosedShare_convexSum (fun i => (ht i).le) hsum
            hm).2.isKeptSet_supportMask)).IsNonnegFixedPoint
        ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
          (G.isClosedShare_convexSum (fun i => (ht i).le) hsum hm).2.isKeptSet_supportMask))
        ((G.cutIf cut).maskSubShares
          ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
            (G.isClosedShare_convexSum (fun i => (ht i).le) hsum hm).2.isKeptSet_supportMask)
          ((G.cutIf cut).faceShares (fun R p => ∑ i, t i * m i R p)
            (G.isClosedShare_convexSum (fun i => (ht i).le) hsum hm).2.isKeptSet_supportMask))
        ((G.cutIf cut).repricedChargedLfp γ (fun R p => ∑ i, t i * m i R p)) ∧
      G.IsProperLaw ((G.cutIf cut).repricedOutput γ (fun R p => ∑ i, t i * m i R p)) ∧
      (∀ R (p : G.Production R), 0 < (fun R p => ∑ i, t i * m i R p) R p →
        0 < (G.cutIf cut).repricedOutput γ (fun R p => ∑ i, t i * m i R p) R p) ∧
      G.IsSubcriticalLaw
        ((G.cutIf cut).repricedOutput γ (fun R p => ∑ i, t i * m i R p))) ∧
    (∀ (γ' m m' : G.ProdFun) (t : ℝ), G.IsPositiveCharge γ' → 0 ≤ t → t ≤ 1 →
      G.IsShareVector m → G.IsShareVector m' →
      (G.cutIf cut).IsNonnegFixedPoint (fun R p => t * γ R p + (1 - t) * γ' R p)
          (fun R p => t * m R p + (1 - t) * m' R p)
          ((G.cutIf cut).chargedLfp (fun R p => t * γ R p + (1 - t) * γ' R p)
            (fun R p => t * m R p + (1 - t) * m' R p)) ∧
        G.IsProperLaw (G.drawnChart cut (fun R p => t * γ R p + (1 - t) * γ' R p)
          (fun R p => t * m R p + (1 - t) * m' R p)) ∧
        G.IsPositiveLaw (G.drawnChart cut (fun R p => t * γ R p + (1 - t) * γ' R p)
          (fun R p => t * m R p + (1 - t) * m' R p)) ∧
        G.IsSubcriticalLaw (G.drawnChart cut (fun R p => t * γ R p + (1 - t) * γ' R p)
          (fun R p => t * m R p + (1 - t) * m' R p))) := by
  refine ⟨fun n t m ht hsum hm => ?_, fun n m a hm => ?_, fun n t m ht hsum hm hgate => ?_,
    fun γ' m m' t hγ' ht0 ht1 hm hm' => ?_⟩
  · have h := G.isShareVector_convexSum ht hsum hm
    exact ⟨h,
        ChargedLfp.isNonnegFixedPoint_chargedLfp
            hadm.charge_pos h.1
        (G.cutIf_productive cut hadm.productive), drawnChart_safe hadm cut h⟩
  · have h := G.isShareVector_rowAssembly a hm
    exact ⟨h,
        ChargedLfp.isNonnegFixedPoint_chargedLfp
            hadm.charge_pos h.1
        (G.cutIf_productive cut hadm.productive), drawnChart_safe hadm cut h⟩
  · exact G.cutIf_repricedOutput_pricing cut hadm.charge_pos
      (G.isClosedShare_convexSum (fun i => (ht i).le) hsum hm) hgate
  · have hγt : G.IsPositiveCharge (fun R p => t * γ R p + (1 - t) * γ' R p) :=
      G.convex_mult_pos hadm.charge_pos hγ' ht0 ht1
    have hadm' : G.IsAdmissibleGrammar s (fun R p => t * γ R p + (1 - t) * γ' R p) :=
      IsAdmissibleGrammar.mk hadm.preconditioned hadm.productive
        (hγt.isActiveCharge s)
    have hmt : G.IsShareVector (fun R p => t * m R p + (1 - t) * m' R p) :=
      ⟨G.convex_mult_pos hm.1 hm'.1 ht0 ht1, G.isShareNormalized_convex hm.2 hm'.2⟩
    exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
        hadm'.charge_pos hmt.1
        (G.cutIf_productive cut hadm.productive), drawnChart_safe hadm' cut hmt⟩

/-- **Shares are apportionments of the accumulated charge.** At an admissible charge, on either
arm, for a share vector `m` with drawn rows `P` and from-zero solves `Γ̄` (through the
productions, `Γ̄(·)`) of the priced skeleton:
1. `m_p / n_R = P(p|R)·Γ̄(p)/Γ̄(R)`, with `n_R` the number of productions of `R`;
2. these fractions sum to one at every rule;
3. along a two-point share mixture, the fractions mix with the same weights. -/
theorem shareApportionment (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R (p : G.Production R),
      m R p / G.n R = G.drawnChart cut γ m R p *
        (G.cutIf cut).prodChargeFun γ ((G.cutIf
            cut).chargedLfp γ m) R p /
          (G.cutIf cut).chargedLfp γ m R) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R,
      ∑ p : G.Production R, G.drawnChart cut γ m R p *
        (G.cutIf cut).prodChargeFun γ ((G.cutIf
            cut).chargedLfp γ m) R p /
          (G.cutIf cut).chargedLfp γ m R = 1) ∧
    (∀ (m m' : G.ProdFun) (t : ℝ), G.IsShareVector m → G.IsShareVector m' → 0 ≤ t → t ≤ 1 →
      ∀ R (p : G.Production R),
        G.drawnChart cut γ (fun R p => t * m R p + (1 - t) * m' R p) R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).chargedLfp γ
              (fun R p => t * m R p + (1 - t) * m' R p)) R p /
            (G.cutIf cut).chargedLfp γ (fun R p =>
                t * m R p + (1 - t) * m' R p) R =
          t * (G.drawnChart cut γ m R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf
                cut).chargedLfp γ m) R p /
              (G.cutIf cut).chargedLfp γ m R) +
          (1 - t) * (G.drawnChart cut γ m' R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf
                cut).chargedLfp γ m') R p /
              (G.cutIf cut).chargedLfp γ m' R)) := by
  have hfix : ∀ m : G.ProdFun, G.IsShareVector m →
      (G.cutIf cut).IsNonnegFixedPoint γ m ((G.cutIf
          cut).chargedLfp γ m) :=
      fun m hm =>
    ChargedLfp.isNonnegFixedPoint_chargedLfp
        hadm.charge_pos hm.1
      (G.cutIf_productive cut hadm.productive)
  have hclosed : ∀ m : G.ProdFun, G.IsShareVector m →
      (G.cutIf cut).IsClosedShare m := fun m hm =>
    hm.isClosedShare
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hone : ∀ m : G.ProdFun, G.IsShareVector m → ∀ R (p : G.Production R),
      m R p / G.n R = G.drawnChart cut γ m R p *
        (G.cutIf cut).prodChargeFun γ ((G.cutIf
            cut).chargedLfp γ m) R p /
          (G.cutIf cut).chargedLfp γ m R := by
    intro m hm R p
    have hW := chargedLfp_pos_of_fixedPoint hγ (hclosed m hm) (hfix m hm) R
    have hn : (G.n R : ℝ) ≠ 0 := by
      have : G.n R ≠ 0 := G.n_ne_zero R
      exact_mod_cast this
    have h := share_eq_of_chart hγ (hclosed m hm) (hfix m hm) R p
    rw [h, drawnChart_eq]
    have hnH : ((G.cutIf cut).n R : ℝ) = G.n R := rfl
    rw [hnH]
    field_simp
    rfl
  refine ⟨hone, fun m hm R => ?_, fun m m' t hm hm' ht0 ht1 R p => ?_⟩
  · have hW := chargedLfp_pos_of_fixedPoint hγ (hclosed m hm) (hfix m hm) R
    have h := chargedLfp_eq_sum_chart_mul hγ (hclosed m hm) (hfix m hm) R
    rw [← Finset.sum_div, div_eq_one_iff_eq hW.ne']
    exact h.symm
  · have hmt : G.IsShareVector (fun R p => t * m R p + (1 - t) * m' R p) :=
      ⟨G.convex_mult_pos hm.1 hm'.1 ht0 ht1, G.isShareNormalized_convex hm.2 hm'.2⟩
    calc _ = (t * m R p + (1 - t) * m' R p) / G.n R := (hone _ hmt R p).symm
      _ = t * (m R p / G.n R) + (1 - t) * (m' R p / G.n R) := by ring
      _ = _ := by rw [hone m hm R p, hone m' hm' R p]

end Skeleton

end PricedGrammars
