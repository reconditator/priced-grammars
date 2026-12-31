/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.CoreRuleSetProfile
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.SpineRootChoice

/-!
# The deficit of a core rule's share scale, production by production

At a positive charge and a solved charge `x` of a closed share profile `m`, with priced law
`P = P_x`, let `z` be the killed region's potential with boundary `x|_{V₀}`: the potential, under
the taboo kernel of `M_P` at `V₀`, of the charge per node plus the expected charge
`M_P(V₀-part of x)` of the references into `V₀`. Then `x = z + h′` with `h′` the harmonic part of
`x` under the taboo kernel, harmonic for the killed region's mean matrix off `V₀`. Where `P` has row
mass one on `V₀`, cutting at the core rule set, the reduced profile of the blocks rooted at a
production `p` of a core rule `R` carries the share `m_p` less
`P(p|R)·Σ_{S ∉ V₀} c_p(S)·h′(S)/x(R)`; summed over `p`, `ms^{V₀}_R = 1 − (M_{V₀,¬V₀}h′)(R)/x(R)`. At
a share profile and that row mass, the solved charge on a finite core rule set is the inlined law's
expected charge plus the first-entrance potential of `M_{V₀,¬V₀}h′`.

## Main results

* `CountableSkeleton.potential_taboo_add_harmonicPart_taboo` — closed share profile, positive
  charge, solved charge: `z + h′ = x` with `h′` the harmonic part under the taboo kernel.
* `CountableSkeleton.tsum_reducedProfile_node_add` — closed share profile, positive charge,
  solved charge, row mass one at `R`: for every production `p` of `R`,
  `Σ_{blk rooted at p} sp_{V₀}(blk) + P(p|R)·Σ_{S ∉ V₀} c_p(S)(x − z)(S)/x(R) = m_p`.
* `CountableSkeleton.coreShareScale_add_smul_indicator_div` — closed share profile, positive
  charge, solved charge, row mass one on `V₀`: `ms^{V₀}_R + (M_P (x − z)|_{¬V₀})(R)/x(R) = 1`.
* `CountableSkeleton.isHarmonic_restrict_sub_potential_taboo` — closed share profile, positive
  charge, solved charge: `x − z` restricted to the rules outside `V₀` is harmonic for the killed
  region's mean matrix.
* `CountableSkeleton.eq_expectedCharge_inlineOnto_add_potential` — finite `V₀`, share
  profile, positive charge, solved charge, a block at each core rule, row mass one on `V₀`:
  `x|_{V₀} = Γ̄^γ_{P^{V₀}} + Σ_n (M^{V₀})^n (M_{V₀,¬V₀}(x − z))`, the expected charge of the
  inlined law on the inlined grammar plus a first-entrance potential.

## Modeling decisions

* **The potential with boundary.** `z` is written as the potential of the taboo kernel
  `(M_P).taboo V₀` at the source `d_P + M_P • V₀.indicator x`; off `V₀` it is the killed region's
  least solution with boundary values `x|_{V₀}`. No new name is given to it.
* **Additive forms.** The identities are stated with sums instead of truncated differences
  (`m_p = … + …`, `ms + … = 1`); `x − z` is a truncated difference, exact because `z ≤ x`.
* **Blocks rooted at a production** are the blocks `.node p ch` over all child blocks `ch`.
* **Row mass one.** The per-production identity reads row mass one of the priced law at the core
  rule `R` only; the summed identity and the decomposition of `x|_{V₀}` read it on all of `V₀`.

## Scope

The subcone of excessive vectors cut out by these pairs, its properness in general and the question
which of its points arise from a profile are not treated. Without row mass one of the priced law
nothing is said of the reduced profile or of a core rule's share scale.

## Tags

countable skeleton, core rule set, reduced profile, share scale, deficit, killed region,
potential, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (V₀ : Set V)
variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### The killed region at a charge with boundary values -/

open Classical in
/-- At a charge `γ'` that adds to `γ` the boundary values `x` of the references into `V₀`, the
accumulated charge of a block is its accumulated charge plus the boundary values of its core-rule
leaves. -/
theorem accumulatedCharge_killedRegion_eq_add {γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S) {R : V}
    (blk : G.Block V₀ R) :
    Derivation.accumulatedCharge (G := G.killedRegion V₀) γ' blk =
      Derivation.accumulatedCharge (G := G.killedRegion V₀) γ blk +
        ∑' S, (G.blockMult V₀ blk S : ℝ≥0∞) * x S := by
  induction blk with
  | node p ch ih =>
    rw [Derivation.accumulatedCharge_node, Derivation.accumulatedCharge_node, hγ']
    simp_rw [ih]
    simp_rw [blockMult_node_apply, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
    rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp_rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Finset.sum_add_distrib]
    simp only [Nat.cast_ite, Nat.cast_zero]
    ring

open Classical in
/-- At a charge `γ'` that adds to `γ` the boundary values `x` of the references into `V₀`, the
killed region's charge per node is the charge per node plus the expected boundary value of the
references into `V₀`. -/
theorem chargePerNode_killedRegion_eq {γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S)
    (Q : ∀ R, G.Production R → ℝ≥0∞) :
    (G.killedRegion V₀).chargePerNode γ' Q =
      G.chargePerNode γ Q + G.meanMatrix Q • V₀.indicator x := by
  funext T
  rw [chargePerNode_apply, Pi.add_apply, chargePerNode_apply, NonnegKernel.smul_apply]
  simp_rw [hγ', mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left, meanMatrix_apply,
    ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm (f := fun p S => Q T p * ((if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) *
    x S))]
  congr 1
  refine tsum_congr fun S => tsum_congr fun p => ?_
  by_cases hS : S ∈ V₀
  · rw [if_pos hS, Set.indicator_of_mem hS, mul_assoc]
  · rw [if_neg hS, Set.indicator_of_notMem hS, zero_mul, mul_zero, mul_zero]

open Classical in
/-- The production charge at `γ` is the killed region's production charge at a charge that adds to
`γ` the boundary values `x` of the references into `V₀`. -/
theorem prodCharge_eq_prodCharge_killedRegion {γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S)
    {R : V} (p : G.Production R) :
    G.prodCharge γ x p = (G.killedRegion V₀).prodCharge γ' x p := by
  classical
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, hγ', add_assoc, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun S => ?_
  rw [killedRegion_mult_apply]
  by_cases hS : S ∈ V₀
  · rw [if_pos hS, if_pos hS, Nat.cast_zero, zero_mul, add_zero]
  · rw [if_neg hS, if_neg hS, zero_mul, zero_add]

/-! ### The killed region's potential with boundary `x|_{V₀}` -/

/-- **The solved charge is the killed potential with boundary plus a taboo-harmonic part**: at a
closed share profile, a positive charge and a solved charge, with `L` the taboo kernel of `M_P`
at `V₀`, `L.potential (d_P + M_P • V₀.indicator x) + L.harmonicPart x = x`. -/
theorem potential_taboo_add_harmonicPart_taboo (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) :
    ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
        (G.chargePerNode γ (G.pricingOutput γ m x) +
          G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x) +
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x = x := by
  set M := G.meanMatrix (G.pricingOutput γ m x)
  set L := M.taboo V₀
  have hsol : G.chargePerNode γ (G.pricingOutput γ m x) + M • x = x := funext fun T => by
    rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm T, one_mul]
  have hx' : x = (G.chargePerNode γ (G.pricingOutput γ m x) + M • V₀.indicator x) + L • x := by
    conv_lhs => rw [← hsol, NonnegKernel.smul_eq_taboo_smul_add_smul_indicator M V₀ x]
    rw [add_assoc, add_comm (L • x)]
  exact NonnegKernel.potential_add_harmonicPart hx'

/-- The killed potential with boundary lies below the solved charge. Here `γ` is a positive charge
and `m` is a closed share profile. -/
theorem potential_taboo_le (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) :
    ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
        (G.chargePerNode γ (G.pricingOutput γ m x) +
          G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x) ≤ x := by
  conv_rhs => rw [← potential_taboo_add_harmonicPart_taboo V₀ hγ hm hx]
  exact le_self_add

/-- **`h′ = x − z` is the taboo harmonic part of `x`.** Here `γ` is a positive charge, `m` is a
closed share profile and `x` is a solved charge at `m`. -/
theorem sub_potential_taboo_eq_harmonicPart (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) :
    x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
        (G.chargePerNode γ (G.pricingOutput γ m x) +
          G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x) =
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x := by
  funext T
  have h := congrFun (potential_taboo_add_harmonicPart_taboo V₀ hγ hm hx) T
  rw [Pi.add_apply] at h
  rw [Pi.sub_apply]
  exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top (hx.ne_top T) (le_self_add.trans_eq h))
    h.symm

/-- **The taboo harmonic part is harmonic.** Here `γ` is a positive charge, `m` is a closed share
profile and `x` is a solved charge at `m`. -/
theorem isHarmonic_harmonicPart_taboo (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) :
    ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).IsHarmonic
      (((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x) := by
  set M := G.meanMatrix (G.pricingOutput γ m x)
  have hsol : ∀ T, G.chargePerNode γ (G.pricingOutput γ m x) T + (M • x) T = x T := fun T => by
    rw [← Pi.add_apply, chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm T,
      one_mul]
  have hle : ∀ T, ((M.taboo V₀) • x) T ≤ x T := fun T =>
    (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le M V₀) x T).trans
      (le_add_self.trans_eq (hsol T))
  exact NonnegKernel.isHarmonic_harmonicPart hle fun T => ne_top_of_le_ne_top (hx.ne_top T) (hle T)

/-- **`h′` is in the killed region's harmonic cone**: at a closed share profile, a positive
charge and a solved charge, `x − z` restricted to the rules outside `V₀` is harmonic for the mean
matrix of the priced law restricted to those rules. -/
theorem isHarmonic_restrict_sub_potential_taboo (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) :
    ((G.meanMatrix (G.pricingOutput γ m x)).restrict V₀ᶜ).IsHarmonic fun S : (V₀ᶜ : Set V) =>
      (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
        (G.chargePerNode γ (G.pricingOutput γ m x) +
          G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x)) S := by
  rw [sub_potential_taboo_eq_harmonicPart V₀ hγ hm hx]
  exact (isHarmonic_harmonicPart_taboo V₀ hγ hm hx).restrict_compl

/-! ### The deficit production by production -/

/-- **The deficit production by production**: at a closed share profile, a positive charge and a
solved charge `x` whose priced law has row mass one at the core rule `R`, for every production `p`
of `R`, the reduced profile of the blocks rooted at `p` plus `P(p|R)·Σ_{S ∉ V₀} c_p(S)·h′(S)/x(R)`
is the share `m_p`, where `h′ = x − z` and `z` is the killed potential with boundary `x|_{V₀}`. -/
theorem tsum_reducedProfile_node_add (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V₀)
    (hrm : G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (p : G.Production R) :
    ∑' ch : (∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S),
        G.reducedProfile γ m x V₀ R (.node p ch) +
      G.pricingOutput γ m x R p * (∑' S, ((G.killedRegion V₀).mult R p S : ℝ≥0∞) *
        (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
          (G.chargePerNode γ (G.pricingOutput γ m x) +
            G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x)) S) / x R = m R p := by
  classical
  set P := G.pricingOutput γ m x
  set z := ((G.meanMatrix P).taboo V₀).potential
    (G.chargePerNode γ P + G.meanMatrix P • V₀.indicator x)
  -- the charge with boundary values
  have hfin : ∀ T (p : G.Production T),
      (γ T p : ℝ≥0∞) + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S ≠ ⊤ :=
    fun T p => by
      refine ne_top_of_le_ne_top (prodCharge_ne_top γ hx.ne_top p) ?_
      rw [prodCharge_eq_tsum]
      gcongr with S
      split_ifs <;> simp
  set γ' : ∀ T, G.Production T → ℝ≥0 := fun T p =>
    ((γ T p : ℝ≥0∞) + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S).toNNReal
  have hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S :=
    fun T p => ENNReal.coe_toNNReal (hfin T p)
  -- the killed region's expected charge at `γ'` is `z`
  have hz : (G.killedRegion V₀).expectedCharge γ' P = z := by
    rw [expectedCharge, meanMatrix_killedRegion, chargePerNode_killedRegion_eq V₀ hγ']
  have hzx : z ≤ x := potential_taboo_le V₀ hγ hm hx
  -- the blocks rooted at `p`
  have hR : (G.killedRegion V₀).extinctionVector P R = 1 := by
    rw [← rowMass_eq_extinctionVector]
    exact hrm
  have hsum : ∑' ch : (∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S),
      G.reducedProfile γ m x V₀ R (.node p ch) =
        P R p * (G.killedRegion V₀).prodCharge γ' z p / x R := by
    have hterm : ∀ ch : (∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S),
        G.reducedProfile γ m x V₀ R (.node p ch) =
          (G.killedRegion V₀).derivMass P (.node p ch) *
            Derivation.accumulatedCharge (G := G.killedRegion V₀) γ' (.node p ch) / x R :=
      fun ch => by
        rw [reducedProfile, coe_inlineOntoCharge, accumulatedCharge_killedRegion_eq_add V₀ hγ']
        rfl
    simp_rw [hterm, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
    have h := tsum_derivMass_node_mul_accumulatedCharge_eq (G := G.killedRegion V₀) γ'
      (hx.pricedLaw.toKilledRegion V₀) (R := R) (by rwa [ProperLaw.toKilledRegion_rows,
        hx.pricedLaw_rows]) p
    rw [ProperLaw.toKilledRegion_rows, hx.pricedLaw_rows] at h
    rw [h, prodChargeAtExpected, hz]
  -- the production charge of `p` splits
  have hsplit : G.prodCharge γ x p = (G.killedRegion V₀).prodCharge γ' z p +
      ∑' S, ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * (x - z) S := by
    rw [prodCharge_eq_prodCharge_killedRegion V₀ hγ', prodCharge_eq_tsum, prodCharge_eq_tsum,
      add_assoc, ← ENNReal.tsum_add]
    congr 1
    refine tsum_congr fun S => ?_
    rw [← mul_add, Pi.sub_apply, add_tsub_cancel_of_le (hzx S)]
  rw [hsum, ENNReal.div_add_div_same, ← mul_add, ← hsplit,
    show P R p = m R p * x R / G.prodCharge γ x p from pricingOutput_apply γ m x R p,
    ENNReal.div_mul_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hx.ne_top p),
    ENNReal.mul_div_cancel_right (hx.pos R).ne' (hx.ne_top R)]

/-- **The deficit summed over the productions**: at a closed share profile, a positive charge and
a solved charge whose priced law has row mass one on `V₀`,
`ms^{V₀}_R + (M_P (x − z)|_{¬V₀})(R)/x(R) = 1`, i.e. `ms^{V₀}_R = 1 − (M_{V₀,¬V₀}h′)(R)/x(R)`. -/
theorem coreShareScale_add_smul_indicator_div (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.coreShareScale γ m x V₀ R +
      (G.meanMatrix (G.pricingOutput γ m x) • V₀ᶜ.indicator
        (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
          (G.chargePerNode γ (G.pricingOutput γ m x) +
            G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x))) R / x R = 1 := by
  rw [sub_potential_taboo_eq_harmonicPart V₀ hγ hm hx,
    ← NonnegKernel.taboo_smul_eq_smul_indicator_compl,
    isHarmonic_harmonicPart_taboo V₀ hγ hm hx,
    ← coreShareScaleDeficit_mul_eq_harmonicPart V₀ hγ hm hx hrm R,
    ENNReal.mul_div_cancel_right (hx.pos R).ne' (hx.ne_top R)]
  exact coreShareScale_add_coreShareScaleDeficit (coreShareScale_le_one V₀ hγ hm hx hrm R)

/-! ### The solved charge on the core rule set -/

/-- **The solved charge on the core rule set is the inlined law's expected charge plus a
first-entrance potential of the killed harmonic part**: on a finite `V₀`, at a share profile, a
positive charge and a solved charge whose priced law has row mass one on `V₀`,
`x|_{V₀} = Γ̄^γ_{P^{V₀}} + Σ_n (M^{V₀})^n (M_{V₀,¬V₀} h′)` with `h′ = x − z`. -/
theorem eq_expectedCharge_inlineOnto_add_potential [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    x R = (G.inlineOnto V₀ hne).expectedCharge (G.inlineOntoCharge γ V₀)
        (fun S blk => G.blockLaw (G.pricingOutput γ m x) V₀ S blk) R +
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).potential
        (fun S : V₀ => (G.meanMatrix (G.pricingOutput γ m x) • V₀ᶜ.indicator
          (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
            (G.chargePerNode γ (G.pricingOutput γ m x) +
              G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x))) S) R := by
  have hc := hm.isClosedShareProfile
  set P := G.pricingOutput γ m x
  set M := G.meanMatrix P
  set KH := M.firstEntranceKernel V₀
  set b := G.pieceExpectedCharge γ P V₀
  set e : V₀ → ℝ≥0∞ := fun S => (M • V₀ᶜ.indicator
    (x - (M.taboo V₀).potential (G.chargePerNode γ P + M • V₀.indicator x))) S
  have he : ∀ S : V₀, e S = G.coreShareScaleDeficit γ m x V₀ S * x S := fun S => by
    simp only [e, M, P]
    rw [sub_potential_taboo_eq_harmonicPart V₀ hγ hc hx,
      ← NonnegKernel.taboo_smul_eq_smul_indicator_compl, isHarmonic_harmonicPart_taboo V₀ hγ hc hx,
      ← coreShareScaleDeficit_mul_eq_harmonicPart V₀ hγ hc hx hrm S]
  have hred : (fun S : V₀ => x S) = (b + e) + KH • fun S : V₀ => x S := by
    funext S
    have hms := coreShareScale_mul_eq V₀ hx hrm S
    have hsum := coreShareScale_add_coreShareScaleDeficit (coreShareScale_le_one V₀ hγ hc hx hrm S)
    calc x S = (G.coreShareScale γ m x V₀ S + G.coreShareScaleDeficit γ m x V₀ S) * x S := by
          rw [hsum, one_mul]
      _ = _ := by
          rw [add_mul, hms, Pi.add_apply, Pi.add_apply, he S]
          simp only [b, KH, M, P]
          ring
  have h2 := congrFun (NonnegKernel.potential_add_harmonicPart hred) R
  rw [harmonicPart_firstEntranceKernel_eq_zero V₀ hγ hm hx hne hrm, add_zero,
    NonnegKernel.potential_add, Pi.add_apply] at h2
  have hd := expectedCharge_inlineOnto V₀ hne γ hx.pricedLaw (by rwa [hx.pricedLaw_rows]) R
  rw [hx.pricedLaw_rows] at hd
  rw [← h2, hd, expectedCharge_eq_potential_firstEntranceKernel]

end CountableSkeleton

end PricedGrammars

end
