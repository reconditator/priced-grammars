/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Finitely many rules: at most one solved charge, and it is exact

On a countable skeleton with finitely many rules (each rule may have countably many productions), at
a charge positive on every production and shares of share scale at most one at every rule, let `x`
be a solved charge: a fixed point of the charged operator finite and positive at every rule. Its
pricing output `P_x` has charge per node `d_x` and mean matrix `M_x`. The charge per node is
positive at every rule, so the spine's least killing `𝔨_x = min_R d_x(R)/x(R)` is positive (a
minimum over finitely many rules), and `d_x + M_x x ≤ x` gives `M_x x ≤ (1 − 𝔨_x)·x`. The entries of
`M_x` are finite (`M_x(R,S) ≤ x(R)/x(S)`), so `M_x` is a finite real matrix, and the
Collatz–Wielandt test bounds its spectral radius by `1 − 𝔨_x < 1`. Below radius one the generations
`M_x^N 𝟙` vanish, which makes any two solved charges comparable both ways: there is at most one.
Below radius one the harmonic part vanishes: `x` is exact, and at share scale one it is the expected
charge of its own pricing output, `x = (I − M_x)⁻¹ d_x`. Under the positive rule floor (RF) at a
share profile on a productive skeleton the least fixed point `Γ̄` is a solved charge, hence the only
one, and every profile is exact. Finally the read-off of a law of finite expected charge prices back
to the law at its unique solved charge.

## Main results

Throughout: finitely many rules (`[Finite V]`, or `[Fintype V]` where the real matrix is read), a
charge positive on every production (`IsPositiveCharge`) where a result needs it, `x` a solved
charge.
* `CountableSkeleton.IsSolvedCharge.meanMatrix_ne_top_of_shareScale_le_one` — at share scale at
  most one, on every countable skeleton: the mean matrix has finite entries (with
  `CountableSkeleton.IsSolvedCharge.meanMatrix_apply_le_div`, `M_x(R,S) ≤ x(R)/x(S)`).
* `CountableSkeleton.IsSolvedCharge.meanMatrix_smul_le` — at share scale at most one, on every
  countable skeleton: `M_x x ≤ (1 − 𝔨_x)·x`.
* `CountableSkeleton.IsSolvedCharge.leastSpineKilling_pos` — `𝔨_x = min_R d_x(R)/x(R) > 0`.
* `CountableSkeleton.IsSolvedCharge.ofReal_realRadius_le`,
  `CountableSkeleton.IsSolvedCharge.one_sub_leastSpineKilling_lt_one`,
  `CountableSkeleton.IsSolvedCharge.realRadius_lt_one` — at share scale at most one:
  `ρ(M_x) ≤ 1 − 𝔨_x < 1` (the first inequality at any charge).
* `CountableSkeleton.IsSolvedCharge.eq_of_finite` — at share scale at most one, two solved
  charges are equal; no productivity and no positivity of the shares is assumed.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_finite` — at share scale at most one, the
  harmonic part at `x` vanishes.
* `CountableSkeleton.IsSolvedCharge.expectedCharge_pricingOutput_of_finite`,
  `CountableSkeleton.IsSolvedCharge.toReal_eq_inv_one_sub_mulVec` — at share scale one (a closed
  profile): `x` is the expected charge of its pricing output, and `x = (I − M_x)⁻¹ d_x`.
* `CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_finite` — productive, a share
  profile, (RF): the solved charges are exactly the least fixed point.
* `CountableSkeleton.leastSpineKilling_chargedLfp_pos`,
  `CountableSkeleton.ofReal_realRadius_chargedLfp_le`,
  `CountableSkeleton.realRadius_chargedLfp_lt_one` — the same hypotheses: the bounds
  at the least fixed point, `ρ(M_sp) ≤ 1 − 𝔨_{Γ̄_sp} < 1`.
* `CountableSkeleton.expectedCharge_pricingOutput_chargedLfp_of_finite` — the same hypotheses: `Γ̄`
  is the expected charge of `P_sp`. That every profile is exact there is
  `CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge` of
  `PricedGrammars.Countable.FixedPointExactFiniteRules`, with fewer hypotheses.
* `CountableSkeleton.IsSolvedCharge.pricingOutput_chartInv_of_finite`,
  `CountableSkeleton.pricingOutput_chargedLfp_chartInv_of_finite` — for a law of finite
  expected charge: the pricing output of its exact read-off at any solved charge is the law; under
  (RF) at the read-off, the pricing output at the least fixed point is the law.

## Modeling decisions

* **The spectral radius** is `Matrix.realRadius` of the real matrix
  `NonnegKernel.toMatrix M_x`, read where the entries are finite (at a solved charge of share
  scale at most one they are); it is compared
  with `1 − 𝔨_x` in `[0, ∞]` through `ENNReal.ofReal`, so that an empty rule type (`𝔨_x = ⊤`, radius
  `0`) needs no case split.
* **The least killing** is `CountableSkeleton.leastSpineKilling`, an infimum over the
  rules; with finitely many rules it is attained, which is where finiteness of the rule type enters.
* **Share scale at most one** replaces "a profile" wherever share scale one is not used: the
  bounds, the uniqueness and exactness hold at any shares with `ms_R(m) ≤ 1`, zero shares allowed.
  The identity `x = Γ̄^γ_{P_x}` needs share scale one (`d_x + M_x x = ms·x`).
* **Uniqueness** compares two solved charges through the vanishing generations of each one's
  output (`CountableSkeleton.IsSolvedCharge.le_of_tendsto_meanMatrix_pow_smul`), so the largest
  ratio of the finite concave argument is not needed.

## Scope

* The rule type is finite in every result that reads the spectral radius, the least killing as a
  minimum, uniqueness or exactness; with infinitely many rules nothing is claimed here (uniqueness
  fails in `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`).
* Existence of a solved charge is assumed in the results on a solved charge `x`; it is proved only
  under (RF) at a share profile on a productive skeleton. Without (RF) the least fixed point can
  vanish at a rule while a solved charge exists
  (`PricedGrammars/Witness/CountableFiniteRuleWitness.lean`).
* The pricing after read-off is proved to return the law at the solved charge of the read-off
  (any solved charge, and the least fixed point under (RF)); the chart's other directions are not
  treated here.

## References

* L. Collatz, *Einschließungssatz für die charakteristischen Zahlen von Matrizen*, Math. Z. 48
  (1942).
* H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. 52 (1950).

## Tags

countable skeleton, finitely many rules, solved charge, uniqueness, spectral radius,
Collatz–Wielandt, exact profile, harmonic part, read-off
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}

/-! ### The mean matrix at a solved charge, on every countable skeleton -/

/-- **The mean matrix lowers a solved charge by the least killing**: at share scale at
most one, `(M_x x)(R) ≤ (1 − 𝔨_x)·x(R)` with `𝔨_x = inf_R d_x(R)/x(R)` (at share scale one, any `k`
at most the killing at `R` may replace `𝔨_x`:
`CountableSkeleton.IsSolvedCharge.meanMatrix_smul_apply_le_one_sub_mul`). -/
theorem IsSolvedCharge.meanMatrix_smul_le (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    (G.meanMatrix (G.pricingOutput γ m x) • x) R ≤ (1 - G.leastSpineKilling γ m x) * x R := by
  have hle := hx.chargePerNode_add_meanMatrix_smul_apply_le (hms R)
  have hd : G.chargePerNode γ (G.pricingOutput γ m x) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top R) (le_self_add.trans hle)
  have hk : G.leastSpineKilling γ m x * x R ≤ G.chargePerNode γ (G.pricingOutput γ m x) R :=
    calc G.leastSpineKilling γ m x * x R ≤ G.spineKilling γ m x R * x R := by
          gcongr; exact leastSpineKilling_le γ m x R
      _ = G.chargePerNode γ (G.pricingOutput γ m x) R :=
          ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)
  calc (G.meanMatrix (G.pricingOutput γ m x) • x) R
      ≤ x R - G.chargePerNode γ (G.pricingOutput γ m x) R := ENNReal.le_sub_of_add_le_left hd hle
    _ ≤ x R - G.leastSpineKilling γ m x * x R := tsub_le_tsub_left hk _
    _ = (1 - G.leastSpineKilling γ m x) * x R := by
      rw [ENNReal.sub_mul fun _ _ => hx.ne_top R, one_mul]

/-- The mean matrix at a solved charge has finite entries at share scale at most one (a form of
`CountableSkeleton.IsSolvedCharge.meanMatrix_apply_ne_top` for every rule at once). -/
theorem IsSolvedCharge.meanMatrix_ne_top_of_shareScale_le_one (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R S : V) :
    G.meanMatrix (G.pricingOutput γ m x) R S ≠ ⊤ :=
  hx.meanMatrix_apply_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)) S

/-! ### Finitely many rules: the least killing and the spectral bound -/

/-- **The spine's least killing is positive** with finitely many rules: `min_R d_x(R)/x(R) > 0` at a
solved charge. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.leastSpineKilling_pos [Finite V] (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) : 0 < G.leastSpineKilling γ m x := by
  have hpos : ∀ R, 0 < G.spineKilling γ m x R := fun R => by
    rw [spineKilling_apply]
    exact ENNReal.div_pos (chargePerNode_pos hγ hx.pricedLaw R).ne' (hx.ne_top R)
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [leastSpineKilling, iInf_of_empty]
    exact ENNReal.zero_lt_top
  · obtain ⟨R, hR⟩ := exists_eq_ciInf_of_finite (f := G.spineKilling γ m x)
    rw [leastSpineKilling, ← hR]
    exact hpos R

/-- `1 − 𝔨_x < 1` at a solved charge, with finitely many rules. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.one_sub_leastSpineKilling_lt_one [Finite V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ) :
    1 - G.leastSpineKilling γ m x < 1 :=
  ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hx.leastSpineKilling_pos hγ).ne'

/-- **The spectral bound** `ρ(M_x) ≤ 1 − min_R d_x(R)/x(R)` at a solved charge, with finitely many
rules and share scale at most one, at any charge; the radius is that of the real matrix of
`M_x`. -/
theorem IsSolvedCharge.ofReal_realRadius_le [Fintype V] [DecidableEq V]
    (hx : G.IsSolvedCharge γ m x) (hms : ∀ R, G.shareScale m R ≤ 1) :
    ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix (G.pricingOutput γ m x))).realRadius ≤
      1 - G.leastSpineKilling γ m x := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, ENNReal.ofReal_zero]
    exact zero_le
  have hK := hx.meanMatrix_ne_top_of_shareScale_le_one hms
  have hk1 : 1 - G.leastSpineKilling γ m x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [← ENNReal.ofReal_toReal hk1]
  refine ENNReal.ofReal_le_ofReal (Matrix.realRadius_le_of_mulVec_le
    (NonnegKernel.toMatrix_nonneg _) (v := fun R => (x R).toReal)
    (fun R => ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)) ENNReal.toReal_nonneg fun R => ?_)
  rw [← congrFun (NonnegKernel.toReal_smul hK hx.ne_top) R, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk1 (hx.ne_top R))
    (hx.meanMatrix_smul_le hms R)

/-- **The output at a solved charge is subcritical**: `ρ(M_x) < 1`, with finitely many rules and
share scale at most one. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.realRadius_lt_one [Fintype V] [DecidableEq V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    (NonnegKernel.toMatrix (G.meanMatrix (G.pricingOutput γ m x))).realRadius < 1 :=
  ENNReal.ofReal_lt_one.mp
    ((hx.ofReal_realRadius_le hms).trans_lt (hx.one_sub_leastSpineKilling_lt_one hγ))

/-- The generations of the output at a solved charge vanish, with finitely many rules and share
scale at most one: `(M_x^N 𝟙)(R) → 0`. Here the charge is positive on every production. -/
theorem IsSolvedCharge.tendsto_meanMatrix_pow_smul_one [Finite V] (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    Tendsto (fun N => (G.meanMatrix (G.pricingOutput γ m x) ^ N • (1 : V → ℝ≥0∞)) R) atTop
      (𝓝 0) := by
  classical
  have := Fintype.ofFinite V
  exact NonnegKernel.tendsto_pow_smul_zero_of_realRadius_lt_one
    (hx.meanMatrix_ne_top_of_shareScale_le_one hms)
    (hx.realRadius_lt_one hγ hms) (fun _ => ENNReal.one_ne_top) R

/-! ### Finitely many rules: uniqueness and exactness -/

/-- **At most one solved charge** with finitely many rules: at a charge positive on every
production and share scale at most one at every rule, two fixed points of the charged operator
finite and positive at every rule are equal. -/
theorem IsSolvedCharge.eq_of_finite [Finite V] (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) : x = y :=
  le_antisymm (hy.le_of_tendsto_meanMatrix_pow_smul hx (hy.tendsto_meanMatrix_pow_smul_one hγ hms))
    (hx.le_of_tendsto_meanMatrix_pow_smul hy (hx.tendsto_meanMatrix_pow_smul_one hγ hms))

/-- **A solved charge is exact** with finitely many rules: at share scale at most one, the harmonic
part at `x` vanishes (at share scale one, on any rule type, a positive least killing suffices:
`CountableSkeleton.IsSolvedCharge.isExactAt_of_leastSpineKilling_pos`). Here `γ` is a positive
charge. -/
theorem IsSolvedCharge.isExactAt_of_finite [Finite V] (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hms : ∀ R, G.shareScale m R ≤ 1) : G.IsExactAt γ m x := by
  classical
  have := Fintype.ofFinite V
  exact NonnegKernel.harmonicPart_eq_zero_of_realRadius_lt_one
    (hx.meanMatrix_ne_top_of_shareScale_le_one hms)
    (hx.realRadius_lt_one hγ hms) hx.ne_top

/-- **A solved charge is the expected charge of its pricing output** with finitely many rules, at
share scale one at every rule: `Γ̄^γ_{P_x} = x`. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.expectedCharge_pricingOutput_of_finite [Finite V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m) :
    G.expectedCharge γ (G.pricingOutput γ m x) = x := by
  have h := expectedCharge_add_harmonicPart hγ hm hx.ne_top
  rwa [(hx.isExactAt_of_finite hγ fun R => (hm R).le : G.harmonicPart γ m x = 0), add_zero] at h

/-- **The resolvent form** `x = (I − M_x)⁻¹ d_x` of a solved charge, with finitely many rules and
share scale one at every rule, in real coordinates. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.toReal_eq_inv_one_sub_mulVec [Fintype V] [DecidableEq V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m) :
    (fun R => (x R).toReal) =
      (1 - NonnegKernel.toMatrix (G.meanMatrix (G.pricingOutput γ m x)))⁻¹ *ᵥ
        fun R => (G.chargePerNode γ (G.pricingOutput γ m x) R).toReal := by
  have hms : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm R).le
  have hK := hx.meanMatrix_ne_top_of_shareScale_le_one hms
  have hsum := Matrix.summable_pow_apply_of_realRadius_lt_one (hx.realRadius_lt_one hγ hms)
  have hd : ∀ R, G.chargePerNode γ (G.pricingOutput γ m x) R ≠ ⊤ := fun R =>
    hx.chargePerNode_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hms R))
  rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum]
  have h := NonnegKernel.potential_eq_neumannSolve hK hd hsum
  rw [← expectedCharge, hx.expectedCharge_pricingOutput_of_finite hγ hm] at h
  funext R
  rw [congrFun h R, ENNReal.toReal_ofReal (Matrix.neumannSolve_nonneg
    (NonnegKernel.toMatrix_nonneg _) (fun _ => ENNReal.toReal_nonneg) R)]

/-! ### Under the positive rule floor (RF): the least fixed point is the solved charge -/

/-- **Under the positive rule floor (RF) the least fixed point is the only solved charge** with
finitely many rules: on a productive skeleton, at a charge positive on every production and a share
profile with (RF), a vector is a solved charge iff it is `Γ̄_sp`. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_finite [Finite V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  have hΓ := isSolvedCharge_chargedLfp hG hm.1 hrf
  refine ⟨fun hy => hy.eq_of_finite hΓ hγ fun R => (hm.2 R).le, ?_⟩
  rintro rfl
  exact hΓ

/-- **The least killing at the least fixed point is positive** under the positive rule floor (RF),
with finitely many rules, on a productive skeleton at a charge positive on every production and a
share profile. -/
theorem leastSpineKilling_chargedLfp_pos [Finite V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m) :
    0 < G.leastSpineKilling γ m (G.chargedLfp γ m) :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).leastSpineKilling_pos hγ

/-- **The spectral bound at the least fixed point** under the positive rule floor (RF), with
finitely many rules, on a productive skeleton at a share profile: `ρ(M_sp) ≤ 1 − min_R
d_sp(R)/Γ̄_sp(R)`. -/
theorem ofReal_realRadius_chargedLfp_le [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m) :
    ENNReal.ofReal (NonnegKernel.toMatrix
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)))).realRadius ≤
      1 - G.leastSpineKilling γ m (G.chargedLfp γ m) :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).ofReal_realRadius_le fun R => (hm.2 R).le

/-- **The output at the least fixed point is subcritical** under the positive rule floor (RF), with
finitely many rules, on a productive skeleton at a charge positive on every production and a share
profile: `ρ(M_sp) < 1`. -/
theorem realRadius_chargedLfp_lt_one [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m) :
    (NonnegKernel.toMatrix
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)))).realRadius < 1 :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).realRadius_lt_one hγ fun R => (hm.2 R).le

/-- **The least fixed point is the expected charge of its pricing output** under the positive rule
floor (RF), with finitely many rules, on a productive skeleton at a charge positive on every
production and a share profile: `Γ̄^γ_{P_sp} = Γ̄_sp`. -/
theorem expectedCharge_pricingOutput_chargedLfp_of_finite [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hrf : G.HasPositiveRuleFloor γ m) :
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) =
      G.chargedLfp γ m :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).expectedCharge_pricingOutput_of_finite hγ
    hm.2

/-! ### Pricing after read-off -/

/-- **Pricing after read-off at a solved charge returns the law** with finitely many rules: for a
law of finite expected charge at a charge positive on every production, every solved charge `x`
of its exact read-off `sp` prices the law back, `P_x = Q` at `sp`. -/
theorem IsSolvedCharge.pricingOutput_chartInv_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hfin : G.HasFiniteExpectedCharge γ Q.rows)
    (hx : G.IsSolvedCharge γ (G.chartInv γ Q) x) :
    G.pricingOutput γ (G.chartInv γ Q) x = Q.rows := by
  have hpos := expectedCharge_pos hγ Q
  have hy : G.IsSolvedCharge γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) :=
    ⟨hpos, hfin, chargedPhiAtShares_lawFamily hγ Q hfin⟩
  have hms : ∀ R, G.shareScale (G.chartInv γ Q) R ≤ 1 := by
    intro R
    have h := (chargePerNode_add_meanMatrix_smul_pricingOutput (m := G.chartInv γ Q) hγ hfin R)
    rw [chartInv, pricingOutput_lawFamily hγ Q hpos hfin, ← expectedCharge_eq] at h
    rw [← ENNReal.mul_le_mul_iff_left (hpos R).ne' (hfin R), one_mul]
    exact h.symm.le
  rw [hx.eq_of_finite hy hγ hms]
  exact pricingOutput_lawFamily hγ Q hpos hfin

/-- **Pricing after read-off is the identity under the positive rule floor (RF) at the read-off**,
with finitely many rules: for a law of finite expected charge at a charge positive on every
production, if its exact read-off `sp` has (RF), the pricing output of `sp` at its least fixed point
is the law. -/
theorem pricingOutput_chargedLfp_chartInv_of_finite [Finite V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hfin : G.HasFiniteExpectedCharge γ Q.rows)
    (hrf : G.HasPositiveRuleFloor γ (G.chartInv γ Q)) :
    G.pricingOutput γ (G.chartInv γ Q) (G.chargedLfp γ (G.chartInv γ Q)) = Q.rows := by
  have hpos := expectedCharge_pos hγ Q
  have hy : G.IsSolvedCharge γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) :=
    ⟨hpos, hfin, chargedPhiAtShares_lawFamily hγ Q hfin⟩
  exact IsSolvedCharge.pricingOutput_chartInv_of_finite hγ hfin
    (isSolvedCharge_chargedLfp_of_isSolvedCharge hrf hy)

end CountableSkeleton

end PricedGrammars

end
