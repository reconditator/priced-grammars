/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Weights along a charge family that blows up off a kept set

Fix a skeleton `G`, a family `A` of kept productions, a charge `γ` and unnormalised shares `m`.
Where the restricted skeleton `G.maskSub A` is formed, `A` is a kept set (`G.KeptSet`: a nonempty
set of productions at every live rule). Consider a family of charges `γg g` indexed by a real
parameter, each positive, each agreeing with `γ` on the kept productions, and each *tending to
infinity* on every production outside the kept set as `g → ∞`; and a family `Γg g` of nonnegative
fixed points of the charged operator at `(γg g, m)`.

Two regimes are possible, separated by the productivity of the restricted skeleton `G.maskSub A`.
When every rule derives in the restricted skeleton, the solved charges increase to the fixed point
of the production-count-kept operator at `(γ, m, A)` and the removed productions carry an output of
order `1/γg g`. When some rule does not derive there, the solved charges at the deriving rules stay
bounded; at a share vector `m` the solved charges at the non-deriving rules are at least every
off-kept charge floor (hence diverge), the output of a kept production of a non-deriving rule,
priced against the solved charges of its references alone, tends to its full share (its own charge
becomes negligible), and every production of a deriving rule that references a non-deriving rule
loses all of its output.

## Main results

* `MaskChargeLimit.self_le_productionCountKeptPhi`,
  `MaskChargeLimit.le_productionCountKeptChargedLfp` — a fixed point of the family is a
  subsolution of the production-count-kept operator, hence below the production-count-kept solved
  charge.
* `MaskChargeLimit.tendsto_productionCountKeptChargedLfp` — the convergent regime: the solved
  charges converge to the production-count-kept solved charge.
* `MaskChargeLimit.isBigO_pricingOutput_inv` — the output of a removed production is `O(1/γg)`.
* `MaskChargeLimit.exists_bound_of_isProductive` — the divergent regime: the solved charges at a
  rule that derives in the restricted skeleton are bounded uniformly in the parameter.
* `MaskChargeLimit.charge_floor_le`, `MaskChargeLimit.quadratic_floor_le`,
  `MaskChargeLimit.tendsto_atTop_of_not_isProductive` — the solved charge at a rule that does not
  derive in the restricted skeleton is at least every uniform floor on the off-kept charges — in
  particular at least the positive root of `x² + γ_min·x = γ_min·g₀` at the least charge `γ_min` —
  hence diverges.
* `MaskChargeLimit.tendsto_pricingOutput_mul_refCharge_div` — at a non-deriving rule the output of a
  kept production, priced against the solved charges of its references alone, tends to its full
  share.
* `MaskChargeLimit.tendsto_pricingOutput_zero` — a production of a deriving rule that references a
  non-deriving rule loses all of its output.

## Modeling decisions

* **The family is data, not a construction.** `γg` and `Γg` are given functions with hypotheses;
  nothing here builds a fixed point. Uniqueness of the nonnegative fixed point at a positive
  charge and positive unnormalised shares identifies `Γg g` with the from-zero solve wherever
  that is needed, so no choice of fixed point is made.
* **The kept set is read through the restricted skeleton.** In the convergent regime, in the
  output bound and in the bound at a deriving rule, `A` is a kept set, "derives in the restricted
  skeleton" is `(G.maskSub A).IsProductive`, and the production-count-kept objects are transported
  to the restricted skeleton by the identities, where the solve theory at positive unnormalised
  shares applies. The rescaled shares `G.maskSubShares A (G.maskRestrict A m)` are unnormalised
  shares there, but not in general a share vector: their sum over the survivors falls short of the
  production count.
* **The floor reads derivation on the plain family.** `charge_floor_le`, `quadratic_floor_le`,
  `tendsto_atTop_of_not_isProductive` and `tendsto_pricingOutput_mul_refCharge_div` take any family
  `A` (it may keep nothing at a rule) and read "does not derive in the restricted skeleton" as
  `¬ G.IsMaskProductive A S`, derivation through the kept productions of `A`; no restricted skeleton
  is formed. At a kept set the two readings agree (`isProductive_maskSub_of_isMaskProductive`,
  `isMaskProductive_of_isProductive_maskSub`).
* **Lemmas from other modules.** That the production-count-kept operator reads the charge only on
  the kept set, and that its solved charge is the unique nonnegative fixed point above a deriving
  restricted skeleton, are `MaskGatePricing`'s (`MaskChargeLimit.productionCountKeptPhi_congr`,
  `MaskChargeLimit.isNonnegFixedPoint_productionCountKeptChargedLfp`,
  `MaskChargeLimit.eq_productionCountKeptChargedLfp`); that the rescaled shares are positive is
  `MaskChargeLimit.isUnnormalizedShares_maskSubShares_maskRestrict` of `MaskShares`; and the
  increase of the solved charges along a monotone charge family is `MaskChargeLimit.monotone` of
  `ChargedLfp`. All are used here.
* **Unnormalised shares versus share vectors.** Everything except the floor and its consequences
  uses only positivity of `m`; the floor uses that the shares sum to the production count at a live
  rule, which is where the production count cancels against the sum of the shares.
* **The floor is stated at a parameter, not asymptotically.** `charge_floor_le` is a statement about
  a single parameter whose off-kept charges are all at least a bound; divergence is derived from it,
  so no rate is asserted anywhere.

## Scope

The convergent regime assumes the charge family monotone (only there, and only to get monotonicity
of the solved charges); the divergent regime does not. No rate of convergence is proved in either
regime: the output bound off the kept set is a `O(1/γg)` with an unspecified constant, and the
divergent statements are qualitative except for the uniform floor. Nothing here treats a family
indexed by anything other than a real parameter along `atTop`, or a charge family that fails to be
eventually large off the kept set. The convergent regime and the bounds at a deriving rule are
stated at a kept set only; the floor and its consequences hold for any family. No probability row is
formed, tilted or edited: every output is read from the solved charges.

## Tags

skeleton, kept set, mask, charge limit, fixed point, pricing output
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped BigOperators

namespace PricedGrammars

namespace MaskChargeLimit

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
  {A : ∀ R, Finset (G.Production R)} {γg : ℝ → G.ProdFun} {Γg : ℝ → V → ℝ}

/-! ### The production-count-kept operator reads only the kept charges -/

/-! ### The production-count-kept solved charge on the restricted skeleton -/

/-! ### The solved charges of the family against the production-count-kept operator -/

/-- **A fixed point of the family is a subsolution of the production-count-kept operator**: dropping
the productions whose charge is being sent away raises the operator, and on the kept set the family
charge is the fixed charge. Here `m` are unnormalised shares, every rule keeps at least one
production, every `γg g` is a positive charge and every `Γg g` is nonnegative. -/
theorem self_le_productionCountKeptPhi (hA : G.IsKeptSet A) (hm : G.IsUnnormalizedShares m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) (g : ℝ) (R : V) :
    Γg g R ≤ G.productionCountKeptPhi γ m A (Γg g) R := by
  have h1 := G.chargedPhiAtShares_le_productionCountKeptPhi (γg g) (hγgpos g) A (m := m) (m' := m)
    (fun R p => (hm R p).le) (fun R p _ => (hm R p).le) (fun R p _ => le_refl _)
    (fun R => by obtain ⟨p, hp⟩ := hA R; exact ⟨p, hp, hm R p⟩) (hΓg g).1 R
  rw [(hΓg g).2 R] at h1
  rwa [productionCountKeptPhi_congr (fun R p hp => hγgkeep g R p hp) (Γg g) R] at h1

/-- **A fixed point of the family is below the production-count-kept solved charge** when every rule
derives in the restricted skeleton. Here `γ` is a positive charge, `m` unnormalised shares, every
`γg g` a positive charge equal to `γ` on the kept productions, and every `Γg g` nonnegative. -/
theorem le_productionCountKeptChargedLfp {A : G.KeptSet} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hΓg : ∀ g,
        G.IsNonnegFixedPoint (γg g) m (Γg g)) (hprod : (G.maskSub A).Productive) (g : ℝ)
    (R : V) : Γg g R ≤ G.productionCountKeptChargedLfp γ m A R := by
  have hsub : (G.maskSub A).IsSubsolution (G.maskCharge γ A)
      (G.maskSubShares A (G.maskRestrict A m)) (Γg g) := by
    refine ⟨(hΓg g).1, fun S => ?_⟩
    rw [G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict A γ m]
    exact self_le_productionCountKeptPhi A.2 hm hγgpos hγgkeep hΓg g S
  exact ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution
    (G.isPositiveCharge_maskCharge γ hγ A) (isUnnormalizedShares_maskSubShares_maskRestrict hm A)
        hsub
    (isNonnegFixedPoint_productionCountKeptChargedLfp hγ hm hprod).isSupersolution R

/-! ### The convergent regime -/

/-- **The solved charges converge to the production-count-kept solved charge** when every rule
derives in the restricted skeleton and the charge family is monotone and blows up off the kept set.
Here `γ` is a positive charge, `m` unnormalised shares, every `γg g` a positive charge equal to `γ`
on the kept productions, and every `Γg g` a nonnegative fixed point at `γg g`. -/
theorem tendsto_productionCountKeptChargedLfp {A : G.KeptSet}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g)) (hγgmono : Monotone γg)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) (hprod : (G.maskSub A).Productive) :
    Tendsto Γg atTop (𝓝 (G.productionCountKeptChargedLfp γ m A)) := by
  classical
  have hmono : Monotone Γg := monotone hm hγgpos hγgmono hΓg
  have hbdd : ∀ R : V, BddAbove (Set.range fun g => Γg g R) := by
    intro R
    refine ⟨G.productionCountKeptChargedLfp γ m A R, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact le_productionCountKeptChargedLfp hγ hm hγgpos hγgkeep hΓg hprod g R
  set L : V → ℝ := fun R => ⨆ g : ℝ, Γg g R with hLdef
  have hlim : ∀ R : V, Tendsto (fun g => Γg g R) atTop (𝓝 (L R)) := fun R =>
    tendsto_atTop_ciSup (fun a b hab => hmono hab R) (hbdd R)
  have hL0 : ∀ R, 0 ≤ L R := fun R =>
    le_trans ((hΓg 0).1 R) (le_ciSup (hbdd R) (0 : ℝ))
  have hLfix : ∀ R, G.productionCountKeptPhi γ m A L R = L R := by
    intro R
    have hdest : ∀ (p : G.Production R),
        Tendsto (fun g => ∑ S : V, (G.mult R p S : ℝ) * Γg g S) atTop
          (𝓝 (∑ S : V, (G.mult R p S : ℝ) * L S)) :=
      fun p => tendsto_finsetSum _ fun S _ => (hlim S).const_mul _
    have hterm : ∀ p : G.Production R,
        Tendsto (fun g => m R p * (G.prodCharge (γg g) (Γg g) p)⁻¹) atTop
          (𝓝 (if p ∈ A R then m R p * (G.prodCharge γ L p)⁻¹ else 0)) := by
      intro p
      by_cases hp : p ∈ A R
      · rw [if_pos hp]
        have heq : (fun g => G.prodCharge (γg g) (Γg g) p)
            = fun g => γ R p + ∑ S : V, (G.mult R p S : ℝ) * Γg g S := by
          funext g
          simp only [Skeleton.prodCharge, hγgkeep g R p hp]
        have hval : G.prodCharge γ L p = γ R p + ∑ S : V, (G.mult R p S : ℝ) * L S := rfl
        have hcm : Tendsto (fun g => G.prodCharge (γg g) (Γg g) p) atTop
            (𝓝 (G.prodCharge γ L p)) := by
          rw [heq, hval]
          exact tendsto_const_nhds.add (hdest p)
        exact ((hcm.inv₀
          (ne_of_gt (ChargedSolveDynamics.prodCharge_pos hγ hL0 p))).const_mul _)
      · rw [if_neg hp]
        have hge : ∀ g : ℝ, γg g R p ≤ G.prodCharge (γg g) (Γg g) p := by
          intro g
          have : (0 : ℝ) ≤ ∑ S : V, (G.mult R p S : ℝ) * Γg g S :=
            Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 S)
          simpa [Skeleton.prodCharge] using this
        have hcm : Tendsto (fun g => G.prodCharge (γg g) (Γg g) p) atTop atTop :=
          tendsto_atTop_mono hge (hγgoff R p hp)
        simpa using (hcm.inv_tendsto_atTop).const_mul (m R p)
    have hsum :
        Tendsto (fun g => ∑ p : G.Production R, m R p * (G.prodCharge (γg g) (Γg g) p)⁻¹) atTop
        (𝓝 (∑ p ∈ A R, m R p * (G.prodCharge γ L p)⁻¹)) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (G.Production R)) fun p _ => hterm p
      rwa [Finset.sum_ite_mem, Finset.univ_inter] at h
    have hDpos : 0 < ∑ p ∈ A R, m R p * (G.prodCharge γ L p)⁻¹ := by
      obtain ⟨q, hq⟩ := A.nonempty
      refine lt_of_lt_of_le (mul_pos (hm R q) (inv_pos.2
        (ChargedSolveDynamics.prodCharge_pos hγ hL0 q))) ?_
      exact Finset.single_le_sum (f := fun p => m R p * (G.prodCharge γ L p)⁻¹)
        (fun p _ => mul_nonneg (hm R p).le (inv_nonneg.2
          (ChargedSolveDynamics.prodCharge_pos hγ hL0 p).le)) hq
    have hquot : Tendsto (fun g => Γg g R) atTop
        (𝓝 ((G.n R : ℝ) / ∑ p ∈ A R, m R p * (G.prodCharge γ L p)⁻¹)) := by
      have heq : ∀ g : ℝ, Γg g R
          = (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge (γg g) (Γg g) p)⁻¹ :=
          fun g => by
        rw [← (hΓg g).2 R, Skeleton.chargedPhiAtShares_apply]
      simp only [heq]
      exact tendsto_const_nhds.div hsum hDpos.ne'
    rw [G.productionCountKeptPhi_apply γ m A L]
    exact tendsto_nhds_unique hquot (hlim R)
  rw [← eq_productionCountKeptChargedLfp hγ hm hL0 hLfix]
  exact tendsto_pi_nhds.2 hlim

/-- **The output of a production is at most of the order of the reciprocal of its charge** as `g →
∞`, along positive charges `γ_g` that agree with one charge `γ` on the kept set, at fixed
unnormalised shares, when every rule derives in the restricted skeleton. -/
theorem isBigO_pricingOutput_inv {A : G.KeptSet}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) (hprod : (G.maskSub A).Productive)
    (R : V) (p : G.Production R) :
    (fun g => G.pricingOutput (γg g) m (Γg g) R p) =O[atTop] fun g => (γg g R p)⁻¹ := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  refine Asymptotics.isBigO_of_le' (c :=
      m R p * G.productionCountKeptChargedLfp γ m A R / (G.n R : ℝ))
    atTop fun g => ?_
  have hw : 0 < G.prodCharge (γg g) (Γg g) p :=
    ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p
  have hγg : 0 < γg g R p := hγgpos g R p
  have hle : γg g R p ≤ G.prodCharge (γg g) (Γg g) p := by
    have : (0 : ℝ) ≤ ∑ S : V, (G.mult R p S : ℝ) * Γg g S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 S)
    simpa [Skeleton.prodCharge] using this
  have hWle : Γg g R ≤ G.productionCountKeptChargedLfp γ m A R :=
    le_productionCountKeptChargedLfp hγ hm hγgpos hγgkeep hΓg hprod g R
  have hP : 0 ≤ G.pricingOutput (γg g) m (Γg g) R p := by
    rw [Skeleton.pricingOutput_apply]
    exact div_nonneg (mul_nonneg (hm R p).le ((hΓg g).1 R)) (mul_nonneg hn.le hw.le)
  have hrhs : m R p * G.productionCountKeptChargedLfp γ m A R / (G.n R : ℝ) * (γg g R p)⁻¹
      = m R p * G.productionCountKeptChargedLfp γ m A R / ((G.n R : ℝ) * γg g R p) := by
    field_simp
  rw [Real.norm_of_nonneg hP, Real.norm_of_nonneg (inv_nonneg.2 hγg.le),
    Skeleton.pricingOutput_apply, hrhs]
  exact div_le_div₀ (mul_nonneg (hm R p).le (le_trans ((hΓg g).1 R) hWle))
    (mul_le_mul_of_nonneg_left hWle (hm R p).le) (mul_pos hn hγg)
    (mul_le_mul_of_nonneg_left hle hn.le)

/-! ### The divergent regime -/

/-- **The solved charges at a rule that derives in the restricted skeleton are bounded**, uniformly
in the parameter: a derivation inside the kept set uses only the fixed charges. Here `m` are
unnormalised shares, every rule keeps at least one production, and every `γg g` is a positive charge
equal to `γ` on the kept productions. -/
theorem exists_bound_of_isProductive {A : G.KeptSet}
    (hm : G.IsUnnormalizedShares m) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) {S : V}
    (hS : (G.maskSub A).IsProductive S) : ∃ C : ℝ, ∀ g : ℝ, Γg g S ≤ C := by
  classical
  induction hS with
  | @step S p _ ih =>
      have hq : p.1 ∈ A S := p.2
      have hbound : ∀ T : V, ∃ c : ℝ, ∀ g : ℝ, (G.mult S p.1 T : ℝ) * Γg g T ≤ c := by
        intro T
        by_cases hT : G.mult S p.1 T = 0
        · exact ⟨0, fun g => by simp [hT]⟩
        · obtain ⟨C, hC⟩ := ih T hT
          exact ⟨(G.mult S p.1 T : ℝ) * C,
            fun g => mul_le_mul_of_nonneg_left (hC g) (Nat.cast_nonneg _)⟩
      choose c hc using hbound
      refine ⟨(G.n S : ℝ) * (γ S p.1 + ∑ T : V, c T) / m S p.1, fun g => ?_⟩
      have hw : ∀ p' : G.Production S, 0 < G.prodCharge (γg g) (Γg g) p' :=
        fun p' => ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p'
      have hcb : G.prodCharge (γg g) (Γg g) p.1 ≤ γ S p.1 + ∑ T : V, c T := by
        have hval : G.prodCharge (γg g) (Γg g) p.1
            = γ S p.1 + ∑ T : V, (G.mult S p.1 T : ℝ) * Γg g T := by
          simp only [Skeleton.prodCharge, hγgkeep g S p.1 hq]
        rw [hval]
        have hsum := Finset.sum_le_sum (f := fun T : V => (G.mult S p.1 T : ℝ) * Γg g T)
          (g := fun T : V => c T) (s := Finset.univ) fun T _ => hc T g
        linarith
      have hbpos : 0 < γ S p.1 + ∑ T : V, c T := lt_of_lt_of_le (hw p.1) hcb
      have h1 : m S p.1 / (γ S p.1 + ∑ T : V, c T)
          ≤ m S p.1 * (G.prodCharge (γg g) (Γg g) p.1)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (hw p.1) hcb) (hm S p.1).le
      have h2 : m S p.1 * (G.prodCharge (γg g) (Γg g) p.1)⁻¹
          ≤ ∑ p' : G.Production S, m S p' * (G.prodCharge (γg g) (Γg g) p')⁻¹ :=
        Finset.single_le_sum (f := fun p' => m S p' * (G.prodCharge (γg g) (Γg g) p')⁻¹)
          (fun p' _ => mul_nonneg (hm S p').le (inv_nonneg.2 (hw p').le)) (Finset.mem_univ _)
      have hdpos : 0 < m S p.1 / (γ S p.1 + ∑ T : V, c T) := div_pos (hm S p.1) hbpos
      have heq : Γg g S
          = (G.n S : ℝ) / ∑ p' : G.Production S, m S p' * (G.prodCharge (γg g) (Γg g) p')⁻¹ := by
        rw [← (hΓg g).2 S, Skeleton.chargedPhiAtShares_apply]
      rw [heq]
      calc (G.n S : ℝ) / ∑ p' : G.Production S, m S p' * (G.prodCharge (γg g) (Γg g) p')⁻¹
          ≤ (G.n S : ℝ) / (m S p.1 / (γ S p.1 + ∑ T : V, c T)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdpos (le_trans h1 h2)
        _ = (G.n S : ℝ) * (γ S p.1 + ∑ T : V, c T) / m S p.1 := div_div_eq_mul_div _ _ _

/-- **A uniform floor on the charges off the kept set is a floor on the solved charges at every rule
that does not derive in the restricted skeleton.** Here `m` is a share vector and every `γg g` is a
positive charge. -/
theorem charge_floor_le (hm : G.IsShareVector m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) (g g₀ : ℝ)
    (hoff : ∀ (R : V) (p : G.Production R), p ∉ A R → g₀ ≤ γg g R p) {S : V}
    (hS : ¬ G.IsMaskProductive A S) : g₀ ≤ Γg g S := by
  classical
  by_contra hcon
  push Not at hcon
  set D : Finset V := Finset.univ.filter fun T => ¬ G.IsMaskProductive A T with hDdef
  have hSD : S ∈ D := by simp [hDdef, hS]
  obtain ⟨T₀, hT₀D, hT₀min⟩ := D.exists_min_image (fun T => Γg g T) ⟨S, hSD⟩
  have hT₀ : ¬ G.IsMaskProductive A T₀ := (Finset.mem_filter.1 hT₀D).2
  have hlive : G.n T₀ ≠ 0 := G.n_ne_zero T₀
  have hw : ∀ p : G.Production T₀, 0 < G.prodCharge (γg g) (Γg g) p :=
    fun p => ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p
  have hkey : ∀ p : G.Production T₀, Γg g T₀ < G.prodCharge (γg g) (Γg g) p := by
    intro p
    have hval : G.prodCharge (γg g) (Γg g) p
        = γg g T₀ p + ∑ T : V, (G.mult T₀ p T : ℝ) * Γg g T := rfl
    by_cases hp : p ∈ A T₀
    · have hnot : ¬ ∀ T, G.mult T₀ p T ≠ 0 → G.IsMaskProductive A T :=
        fun h => hT₀ (Skeleton.IsMaskProductive.step p hp h)
      push Not at hnot
      obtain ⟨T, hTmult, hTprod⟩ := hnot
      have hTD : T ∈ D := by simp [hDdef, hTprod]
      have hTge : Γg g T₀ ≤ Γg g T := hT₀min T hTD
      have hsingle : (G.mult T₀ p T : ℝ) * Γg g T
          ≤ ∑ T' : V, (G.mult T₀ p T' : ℝ) * Γg g T' :=
        Finset.single_le_sum (f := fun T' => (G.mult T₀ p T' : ℝ) * Γg g T')
          (fun T' _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 T')) (Finset.mem_univ T)
      have hone : (1 : ℝ) ≤ (G.mult T₀ p T : ℝ) :=
        Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hTmult)
      have hpos := hγgpos g T₀ p
      have hTnn := (hΓg g).1 T
      rw [hval]
      nlinarith [hsingle, hone, hTge, hTnn, hpos]
    · have hge := hoff T₀ p hp
      have hnn : (0 : ℝ) ≤ ∑ T' : V, (G.mult T₀ p T' : ℝ) * Γg g T' :=
        Finset.sum_nonneg fun T' _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 T')
      have hle : Γg g T₀ ≤ Γg g S := hT₀min S hSD
      rw [hval]
      linarith
  have hDenpos : 0 < ∑ p : G.Production T₀, m T₀ p * (G.prodCharge (γg g) (Γg g) p)⁻¹ :=
    Skeleton.sum_mul_inv_prodCharge_pos hm.1 hw
  have hne : (Finset.univ : Finset (G.Production T₀)).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_univ]; exact Nat.pos_of_ne_zero hlive)
  have hstrict : ∑ p : G.Production T₀, Γg g T₀ * (m T₀ p * (G.prodCharge (γg g) (Γg g) p)⁻¹)
      < ∑ p : G.Production T₀, m T₀ p := by
    refine Finset.sum_lt_sum_of_nonempty hne fun p _ => ?_
    have hwinv : Γg g T₀ * (G.prodCharge (γg g) (Γg g) p)⁻¹ < 1 := by
      rw [← div_eq_mul_inv]
      exact (div_lt_one (hw p)).2 (hkey p)
    have hrw : Γg g T₀ * (m T₀ p * (G.prodCharge (γg g) (Γg g) p)⁻¹)
        = m T₀ p * (Γg g T₀ * (G.prodCharge (γg g) (Γg g) p)⁻¹) := by ring
    rw [hrw]
    calc m T₀ p * (Γg g T₀ * (G.prodCharge (γg g) (Γg g) p)⁻¹)
        < m T₀ p * 1 := by exact mul_lt_mul_of_pos_left hwinv (hm.1 T₀ p)
      _ = m T₀ p := mul_one _
  have heq : Γg g T₀ * ∑ p : G.Production T₀, m T₀ p * (G.prodCharge (γg g) (Γg g) p)⁻¹
      = (G.n T₀ : ℝ) := by
    have h := (hΓg g).2 T₀
    rw [Skeleton.chargedPhiAtShares_apply] at h
    rw [← h]
    exact div_mul_cancel₀ _ hDenpos.ne'
  rw [← Finset.mul_sum, heq, hm.2 T₀] at hstrict
  exact lt_irrefl _ hstrict

/-- **The positive root of `x² + γ_min·x = γ_min·g₀` at the least charge `γ_min` is a floor on the
solved charge at every rule that does not derive in the restricted skeleton**, once every charge off
the kept set is at least `g₀`. Here `m` is a share vector, every `γg g` is a positive charge and
`g₀` is nonnegative. -/
theorem quadratic_floor_le [Nonempty ((R : V) × G.Production R)]
    (hm : G.IsShareVector m) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) (g g₀ : ℝ) (hg₀ : 0 ≤ g₀)
    (hoff : ∀ (R : V) (p : G.Production R), p ∉ A R → g₀ ≤ γg g R p) {S : V}
    (hS : ¬ G.IsMaskProductive A S) :
    (Real.sqrt (G.leastCharge (γg g) ^ 2 + 4 * G.leastCharge (γg g) * g₀) -
      G.leastCharge (γg g)) / 2 ≤ Γg g S := by
  refine le_trans ?_ (charge_floor_le hm hγgpos hΓg g g₀ hoff hS)
  have hc : 0 < G.leastCharge (γg g) := (Skeleton.leastCharge_pos_iff (γg g)).2 (hγgpos g)
  have hle : G.leastCharge (γg g) ^ 2 + 4 * G.leastCharge (γg g) * g₀
      ≤ (G.leastCharge (γg g) + 2 * g₀) ^ 2 := by nlinarith
  have h1 : Real.sqrt (G.leastCharge (γg g) ^ 2 + 4 * G.leastCharge (γg g) * g₀)
      ≤ G.leastCharge (γg g) + 2 * g₀ :=
    le_trans (Real.sqrt_le_sqrt hle) (le_of_eq (Real.sqrt_sq (by linarith)))
  linarith

/-- **The solved charge at a rule that does not derive in the restricted skeleton diverges.** Here
`m` is a share vector, every `γg g` is a positive charge, and the charge of every production off the
kept set tends to infinity with `g`. -/
theorem tendsto_atTop_of_not_isProductive (hm : G.IsShareVector m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) {S : V}
    (hS : ¬ G.IsMaskProductive A S) : Tendsto (fun g => Γg g S) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun b => ?_
  have hev : ∀ᶠ g in atTop, ∀ (R : V) (p : G.Production R), p ∉ A R → b ≤ γg g R p := by
    rw [Filter.eventually_all]
    intro R
    rw [Filter.eventually_all]
    intro p
    by_cases hp : p ∈ A R
    · exact Eventually.of_forall fun g h => absurd hp h
    · exact ((hγgoff R p hp).eventually_ge_atTop b).mono fun g hg _ => hg
  exact hev.mono fun g hg => charge_floor_le hm hγgpos hΓg g b hg hS

/-- **At a rule that does not derive in the restricted skeleton the charge of a kept production
becomes negligible in the limit**: the output of the production, priced against the solved charges
of its references alone, tends to its full share. Here `m` is a share vector, each `γg g` is a
positive charge that agrees with `γ` on the kept productions `A` and tends to infinity off them as
`g` grows, and `Γg g` is a nonnegative fixed point of the operator at `γg g` and `m`. -/
theorem tendsto_pricingOutput_mul_refCharge_div (hm : G.IsShareVector m)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) {R : V}
    (hR : ¬ G.IsMaskProductive A R) {p : G.Production R} (hp : p ∈ A R) :
    Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p * (G.n R : ℝ) *
      (∑ S : V, (G.mult R p S : ℝ) * Γg g S) / (m R p * Γg g R)) atTop (𝓝 1) := by
  classical
  have hnot : ¬ ∀ T, G.mult R p T ≠ 0 → G.IsMaskProductive A T :=
    fun h => hR (Skeleton.IsMaskProductive.step p hp h)
  push Not at hnot
  obtain ⟨T, hTmult, hTprod⟩ := hnot
  have hWT : Tendsto (fun g => Γg g T) atTop atTop :=
    tendsto_atTop_of_not_isProductive hm hγgpos hγgoff hΓg hTprod
  have hWR : Tendsto (fun g => Γg g R) atTop atTop :=
    tendsto_atTop_of_not_isProductive hm hγgpos hγgoff hΓg hR
  have hcm : Tendsto (fun g => G.prodCharge (γg g) (Γg g) p) atTop atTop := by
    refine tendsto_atTop_mono (fun g => ?_) hWT
    have hval : G.prodCharge (γg g) (Γg g) p
        = γg g R p + ∑ T' : V, (G.mult R p T' : ℝ) * Γg g T' := rfl
    have hsingle : (G.mult R p T : ℝ) * Γg g T
        ≤ ∑ T' : V, (G.mult R p T' : ℝ) * Γg g T' :=
      Finset.single_le_sum (f := fun T' => (G.mult R p T' : ℝ) * Γg g T')
        (fun T' _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 T')) (Finset.mem_univ T)
    have hone : (1 : ℝ) ≤ (G.mult R p T : ℝ) :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hTmult)
    have hpos := hγgpos g R p
    have hTnn := (hΓg g).1 T
    rw [hval]
    nlinarith [hsingle, hone, hTnn, hpos]
  have heq : (fun g => G.pricingOutput (γg g) m (Γg g) R p * (G.n R : ℝ) *
      (∑ S : V, (G.mult R p S : ℝ) * Γg g S) / (m R p * Γg g R))
      =ᶠ[atTop] fun g => 1 - γ R p * (G.prodCharge (γg g) (Γg g) p)⁻¹ := by
    filter_upwards [hWR.eventually_gt_atTop 0] with g hg
    have hwpos : 0 < G.prodCharge (γg g) (Γg g) p :=
      ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p
    have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    have hmp : 0 < m R p := hm.1 R p
    have hsum : ∑ S : V, (G.mult R p S : ℝ) * Γg g S = G.prodCharge (γg g) (Γg g) p - γ R p := by
      simp only [Skeleton.prodCharge, hγgkeep g R p hp]
      ring
    rw [Skeleton.pricingOutput_apply, hsum]
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have h0 : Tendsto (fun g => γ R p * (G.prodCharge (γg g) (Γg g) p)⁻¹) atTop (𝓝 0) := by
    simpa using hcm.inv_tendsto_atTop.const_mul (γ R p)
  simpa using tendsto_const_nhds.sub h0

/-- **A production of a deriving rule that references a non-deriving rule loses all of its output.**
Here `m` is a share vector, each `γg g` is a positive charge that agrees with `γ` on the productions
of the kept set `A` (at least one at every rule) and tends to infinity off them as `g` grows, and
`Γg g` is a nonnegative fixed point of the operator at `γg g` and `m`. A rule is deriving when it
has a complete derivation by kept productions. -/
theorem tendsto_pricingOutput_zero {A : G.KeptSet}
    (hm : G.IsShareVector m) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) {R : V}
    (hR : (G.maskSub A).IsProductive R) (p : G.Production R)
    (hex : ∃ S : V, ¬ (G.maskSub A).IsProductive S ∧ G.mult R p S ≠ 0) :
    Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop (𝓝 0) := by
  classical
  obtain ⟨S, hSprod, hSmult⟩ := hex
  obtain ⟨C, hC⟩ := exists_bound_of_isProductive hm.1 hγgpos hγgkeep hΓg hR
  have hWS : Tendsto (fun g => Γg g S) atTop atTop :=
    tendsto_atTop_of_not_isProductive hm hγgpos hγgoff hΓg
      fun h => hSprod (G.isProductive_maskSub_of_isMaskProductive A h)
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  refine squeeze_zero' (g := fun t => m R p * C / (G.n R : ℝ) * (Γg t S)⁻¹)
    (Eventually.of_forall fun g => ?_) ?_ ?_
  · rw [Skeleton.pricingOutput_apply]
    exact div_nonneg (mul_nonneg (hm.1 R p).le ((hΓg g).1 R))
      (mul_nonneg hn.le (ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p).le)
  · filter_upwards [hWS.eventually_gt_atTop 0] with g hg
    have hwpos : 0 < G.prodCharge (γg g) (Γg g) p :=
      ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p
    have hsingle : (G.mult R p S : ℝ) * Γg g S
        ≤ ∑ T' : V, (G.mult R p T' : ℝ) * Γg g T' :=
      Finset.single_le_sum (f := fun T' => (G.mult R p T' : ℝ) * Γg g T')
        (fun T' _ => mul_nonneg (Nat.cast_nonneg _) ((hΓg g).1 T')) (Finset.mem_univ S)
    have hone : (1 : ℝ) ≤ (G.mult R p S : ℝ) :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hSmult)
    have hval : G.prodCharge (γg g) (Γg g) p
        = γg g R p + ∑ T' : V, (G.mult R p T' : ℝ) * Γg g T' := rfl
    have hwge : Γg g S ≤ G.prodCharge (γg g) (Γg g) p := by
      have hpos := hγgpos g R p
      rw [hval]
      nlinarith [hsingle, hone, hg]
    have hrhs : m R p * C / (G.n R : ℝ) * (Γg g S)⁻¹ = m R p * C / ((G.n R : ℝ) * Γg g S) := by
      field_simp
    rw [Skeleton.pricingOutput_apply, hrhs]
    exact div_le_div₀ (mul_nonneg (hm.1 R p).le (le_trans ((hΓg g).1 R) (hC g)))
      (mul_le_mul_of_nonneg_left (hC g) (hm.1 R p).le) (mul_pos hn hg)
      (mul_le_mul_of_nonneg_left hwge hn.le)
  · simpa using hWS.inv_tendsto_atTop.const_mul (m R p * C / (G.n R : ℝ))


end MaskChargeLimit

end PricedGrammars
