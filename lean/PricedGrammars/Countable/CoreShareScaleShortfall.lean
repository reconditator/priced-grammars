/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.InliningDeficitSplit
import PricedGrammars.Countable.InliningShareScale

/-!
# A core rule's share scale where pieces never close

At a solved charge `x` whose priced law `P = P_x` has row mass below one at a core rule `R` (pieces
cut at the core rule set that never close), the share scale identity on the inlined grammar becomes
an inequality: `ms^{V₀}_R·x(R) ≤ d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`. The two sides differ by the
*shortfall*: the mean of the accumulated charge of the infinite pieces below an `R`-node, their
core-rule leaves valued at `x` (the taboo potential with boundary `x|_{V₀}` minus the sum over the
finite blocks). At a positive charge and a closed share profile, the shortfall is positive exactly
where the row mass is below one, and the deficit of the share scale is the spine's escape before the
core rule set plus the shortfall over `x(R)`.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_lt` — a law, a positive charge, a
  finite expected charge at `R` and a finishing probability below one at `R`: the sum over finite
  derivations of mass times accumulated charge is strictly below the expected charge.
* `CountableSkeleton.coreShareScale_mul_le` — any solved charge (no profile, no row-mass, no
  charge hypothesis): `ms^{V₀}_R·x(R) ≤ d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`.
* `CountableSkeleton.coreShareScale_mul_lt_iff` — positive charge, closed share profile, solved
  charge: the inequality is strict iff the priced law's row mass at `R` is below one.
* `CountableSkeleton.coreShareScale_mul_add_add_harmonicPart` — closed share profile, positive
  charge, solved charge: `ms·x(R) + shortfall + 𝔥_{V₀}(R) = x(R)`, with
  `shortfall = d^{V₀}(R) + (M^{V₀} x|)(R) − ms·x(R)` and `𝔥_{V₀}` the harmonic part of `x` under
  the taboo kernel at `V₀`.
* `CountableSkeleton.coreShareScaleDeficit_mul_eq_add` — under the same hypotheses,
  `(1 − ms^{V₀}_R)·x(R) = 𝔥_{V₀}(R) + shortfall`: the deficit is the escape `𝔥_{V₀}(R)/x(R)`
  plus `shortfall/x(R)`.

## Modeling decisions

* **The shortfall as a difference.** It is written as the truncated difference
  `d^{V₀}(R) + (M^{V₀} x|)(R) − ms·x(R)`, exact by `coreShareScale_mul_le`; no new name is given to
  it. Read as the killed region's expected charge at the charge with boundary values minus the sum
  over the finite blocks, it is the part carried by the infinite pieces.
* **Additive forms**, as in `PricedGrammars/Countable/InliningShareScale.lean`.

## Scope

The bound of the deficit by the root-choice law's unfinished mass is not claimed without row mass
one: it fails on an unfloored pass/stop chain
(`PricedGrammars.CountableSkeleton.CoreShareScaleShortfallWitness`).

## Tags

countable skeleton, core rule set, share scale, deficit, infinite piece, shortfall, escape
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Finite derivations fall short of the expected charge where a law does not finish -/

/-- **Where a law does not finish, the finite derivations carry strictly less than the expected
charge**: for a law, a positive charge and a rule `R` with finite expected charge and finishing
probability below one, `Σ_τ mass(τ)·Σ_{u∈τ} γ(p_u) < Γ̄^γ_Q(R)`. -/
theorem tsum_derivMass_mul_accumulatedCharge_lt {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {R : V}
    (hΓ : G.expectedCharge γ Q.rows R ≠ ⊤) (hq : G.extinctionVector Q.rows R < 1) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ <
      G.expectedCharge γ Q.rows R := by
  classical
  set q := G.extinctionVector Q.rows with hqdef
  set Γ := G.expectedCharge γ Q.rows with hΓdef
  have hq1 : ∀ U, q U ≤ 1 := extinctionVector_le_one Q
  have hw1 : ∀ S, ∑' τ : G.Derivation S, G.derivMass Q.rows τ ≤ 1 := fun S => by
    rw [tsum_derivMass]; exact hq1 S
  set π : ∀ p : G.Production R, ℝ≥0∞ := fun p => (G.mult R p).prod fun U k => q U ^ k
  have hπ1 : ∀ p, π p ≤ 1 := fun p => Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hq1 U)
  set B : ∀ p : G.Production R, ℝ≥0∞ :=
    fun p => ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * Γ S
  -- the node terms
  have hnode : ∀ p : G.Production R, ∑' c : (∀ x : Σ S : (G.mult R p).support,
      Fin (G.mult R p S), G.Derivation x.1.1),
        G.derivMass Q.rows (.node p ((G.childrenEquiv p).symm c)) *
          (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ ≤
        Q.rows R p * ((γ R p : ℝ≥0∞) * π p + B p) := by
    intro p
    simp only [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
      Equiv.apply_symm_apply, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    simp only [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,
      tsum_prod_ref p fun U τ => G.derivMass Q.rows τ]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [mul_comm]
      simp only [π, tsum_derivMass, hqdef]
    · refine (ENNReal.tsum_pi_prod_mul_sum_le
        (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
        (fun x τ => G.derivMass Q.rows τ) (fun _ τ => τ.accumulatedCharge γ)
        fun x => hw1 x.1.1).trans ?_
      simp only [B]
      rw [← sum_ref p]
      exact Finset.sum_le_sum fun x _ =>
        tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one Q) x.1.1
  have hΓR : Γ R = ∑' p, Q.rows R p * ((γ R p : ℝ≥0∞) + B p) := by
    rw [hΓdef, expectedCharge_eq_tsum_rows_mul_prodCharge]
    rfl
  -- a production that leads to a piece that does not close
  have hex : ∃ p, Q.rows R p ≠ 0 ∧ π p < 1 := by
    by_contra hne
    push Not at hne
    have h1 : q R = 1 := by
      rw [hqdef, ← generatingMap_extinctionVector Q.rows, generatingMap_apply, ← Q.tsum_rows R]
      refine tsum_congr fun p => ?_
      by_cases hp : Q.rows R p = 0
      · rw [hp, zero_mul]
      · rw [show (G.mult R p).prod (fun S k => q S ^ k) = 1 from
          le_antisymm (hπ1 p) (hne p hp), mul_one]
    exact absurd h1 hq.ne
  obtain ⟨p₀, hp₀, hπ₀⟩ := hex
  rw [tsum_derivation_eq]
  refine (ENNReal.tsum_le_tsum hnode).trans_lt ?_
  rw [hΓR]
  have hle : ∀ p, Q.rows R p * ((γ R p : ℝ≥0∞) * π p + B p) ≤
      Q.rows R p * ((γ R p : ℝ≥0∞) + B p) := fun p =>
    mul_le_mul' le_rfl (add_le_add (mul_le_of_le_one_right' (hπ1 p)) le_rfl)
  refine ENNReal.tsum_lt_tsum (i := p₀)
    (ne_top_of_le_ne_top (hΓR ▸ hΓ) (ENNReal.tsum_le_tsum hle)) hle ?_
  have hterm : Q.rows R p₀ * ((γ R p₀ : ℝ≥0∞) + B p₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (hΓR ▸ hΓ) (ENNReal.le_tsum (f := fun p =>
      Q.rows R p * ((γ R p : ℝ≥0∞) + B p)) p₀)
  have hQtop : Q.rows R p₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p₀)
  have hBtop : B p₀ ≠ ⊤ := by
    intro h
    rw [h, add_top, ENNReal.mul_top hp₀] at hterm
    exact hterm rfl
  refine ENNReal.mul_lt_mul_right hp₀ hQtop ?_
  refine (ENNReal.add_lt_add_iff_right hBtop).mpr ?_
  calc (γ R p₀ : ℝ≥0∞) * π p₀ < (γ R p₀ : ℝ≥0∞) * 1 :=
        ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.mpr (hγ R p₀).ne') ENNReal.coe_ne_top hπ₀
    _ = γ R p₀ := mul_one _

/-! ### The core rule's share scale against the core-rule data -/

variable (V₀ : Set V)
variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

open Classical in
/-- At a finite vector `x`, a charge adding to `γ` the boundary values `x` of the references into
`V₀` exists. -/
theorem exists_boundaryCharge (hfin : ∀ S, x S ≠ ⊤) :
    ∃ γ' : ∀ R, G.Production R → ℝ≥0, ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S := by
  refine ⟨fun T p => ((γ T p : ℝ≥0∞) +
    ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S).toNNReal, fun T p => ?_⟩
  refine ENNReal.coe_toNNReal (ne_top_of_le_ne_top (prodCharge_ne_top γ hfin p) ?_)
  rw [prodCharge_eq_tsum]
  gcongr with S
  split_ifs <;> simp

open Classical in
/-- At a solved charge, the core rule's share scale times `x(R)` is the sum over the blocks of
their mass times their accumulated charge at the charge with boundary values. -/
theorem coreShareScale_mul_eq_tsum_accumulatedCharge (hx : G.IsSolvedCharge γ m x)
    {γ' : ∀ R, G.Production R → ℝ≥0} (hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S) (R : V₀) :
    G.coreShareScale γ m x V₀ R * x R = ∑' blk : G.Block V₀ R,
      (G.killedRegion V₀).derivMass (G.pricingOutput γ m x) blk *
        Derivation.accumulatedCharge (G := G.killedRegion V₀) γ' blk := by
  rw [coreShareScale, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun blk => ?_
  rw [reducedProfile, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R), coe_inlineOntoCharge,
    accumulatedCharge_killedRegion_eq_add V₀ hγ']
  rfl

open Classical in
/-- The killed region's expected charge under the pricing output at `x`, at the charge with boundary
values `γ(p) + Σ_{S ∈ V₀} c_p(S)·x(S)`, is, at a core rule, the expected charge of the piece plus
the first-entrance means applied to `x|_{V₀}`. -/
theorem expectedCharge_killedRegion_boundaryCharge {γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ' : ∀ T p, (γ' T p : ℝ≥0∞) =
      γ T p + ∑' S, (if S ∈ V₀ then (G.mult T p S : ℝ≥0∞) else 0) * x S) (R : V₀) :
    (G.killedRegion V₀).expectedCharge γ' (G.pricingOutput γ m x) R =
      G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
        ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R := by
  rw [expectedCharge, meanMatrix_killedRegion, chargePerNode_killedRegion_eq V₀ hγ',
    NonnegKernel.potential_taboo_add_smul_indicator_apply]
  rfl

/-- **The share scale identity becomes an inequality**: at every solved charge,
`ms^{V₀}_R·x(R) ≤ d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`. -/
theorem coreShareScale_mul_le (hx : G.IsSolvedCharge γ m x) (R : V₀) :
    G.coreShareScale γ m x V₀ R * x R ≤ G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R := by
  obtain ⟨γ', hγ'⟩ := exists_boundaryCharge (γ := γ) V₀ hx.ne_top
  rw [coreShareScale_mul_eq_tsum_accumulatedCharge V₀ hx hγ',
    ← expectedCharge_killedRegion_boundaryCharge V₀ (m := m) hγ']
  have h := tsum_derivMass_mul_accumulatedCharge_le (G := G.killedRegion V₀) γ'
    (extinctionVector_le_one (hx.pricedLaw.toKilledRegion V₀)) R
  rwa [ProperLaw.toKilledRegion_rows, hx.pricedLaw_rows] at h

/-- **The inequality is strict exactly where pieces do not close**: at a positive charge, a closed
share profile and a solved charge, `ms^{V₀}_R·x(R) < d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)` iff the
priced law's row mass at `R` is below one. -/
theorem coreShareScale_mul_lt_iff (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (R : V₀) :
    G.coreShareScale γ m x V₀ R * x R < G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
        ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R ↔
      G.rowMass (G.pricingOutput γ m x) V₀ R < 1 := by
  obtain ⟨γ', hγ'⟩ := exists_boundaryCharge (γ := γ) V₀ hx.ne_top
  have hγ'pos : (G.killedRegion V₀).IsPositiveCharge γ' := fun T p => by
    have h := hγ' T p
    rw [← ENNReal.coe_lt_coe, h]
    exact (ENNReal.coe_lt_coe.mpr (hγ T p)).trans_le le_self_add
  have hrows : (hx.pricedLaw.toKilledRegion V₀).rows = G.pricingOutput γ m x := by
    rw [ProperLaw.toKilledRegion_rows, hx.pricedLaw_rows]
  rw [coreShareScale_mul_eq_tsum_accumulatedCharge V₀ hx hγ',
    ← expectedCharge_killedRegion_boundaryCharge V₀ (m := m) hγ', rowMass_eq_extinctionVector]
  constructor
  · intro hlt
    refine lt_of_le_of_ne (rowMass_eq_extinctionVector (G := G) (G.pricingOutput γ m x) V₀ ▸
      rowMass_le_one hx.pricedLaw V₀ R) fun h1 => hlt.ne ?_
    have h := tsum_derivMass_mul_accumulatedCharge_eq (G := G.killedRegion V₀) γ'
      (hx.pricedLaw.toKilledRegion V₀) (R := R) (by rw [hrows]; exact h1)
    rwa [hrows] at h
  · intro hlt
    have hfin : (G.killedRegion V₀).expectedCharge γ' (G.pricingOutput γ m x) R ≠ ⊤ := by
      rw [expectedCharge_killedRegion_boundaryCharge V₀ (m := m) hγ']
      exact ne_top_of_le_ne_top (hx.ne_top R)
        (pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ hm hx R)
    have h := tsum_derivMass_mul_accumulatedCharge_lt (G := G.killedRegion V₀) hγ'pos
      (hx.pricedLaw.toKilledRegion V₀) (R := R) (by rwa [hrows]) (by rwa [hrows])
    rwa [hrows] at h

/-- **The solved charge at a core rule: share scale, shortfall and escape**: at a closed share
profile, a positive charge and a solved charge, `ms^{V₀}_R·x(R) + shortfall + 𝔥_{V₀}(R) = x(R)`,
where `shortfall = d^{V₀}(R) + (M^{V₀} x|)(R) − ms^{V₀}_R·x(R)` and `𝔥_{V₀}` is the harmonic part
of `x` under the taboo kernel of `M_P` at `V₀`. -/
theorem coreShareScale_mul_add_add_harmonicPart (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V₀) :
    G.coreShareScale γ m x V₀ R * x R +
        (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
          ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R -
          G.coreShareScale γ m x V₀ R * x R) +
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R = x R := by
  rw [add_tsub_cancel_of_le (coreShareScale_mul_le V₀ hx R)]
  have h := congrFun (potential_taboo_add_harmonicPart_taboo V₀ hγ hm hx) R
  rwa [Pi.add_apply, NonnegKernel.potential_taboo_add_smul_indicator_apply] at h

/-- **The deficit is the escape plus the shortfall**: at a closed share profile, a positive charge
and a solved charge, `(1 − ms^{V₀}_R)·x(R) = 𝔥_{V₀}(R) + shortfall`, so
`1 − ms^{V₀}_R = 𝔥_{V₀}(R)/x(R) + shortfall/x(R)`. -/
theorem coreShareScaleDeficit_mul_eq_add (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V₀) :
    G.coreShareScaleDeficit γ m x V₀ R * x R =
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R +
        (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
          ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R -
          G.coreShareScale γ m x V₀ R * x R) := by
  have h := coreShareScale_mul_add_add_harmonicPart V₀ hγ hm hx R
  rw [coreShareScaleDeficit, ENNReal.sub_mul fun _ _ => hx.ne_top R, one_mul]
  refine ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top (hx.ne_top R) ?_) ?_
  · exact le_add_right (le_add_right le_rfl) |>.trans_eq h
  · rw [add_comm (NonnegKernel.harmonicPart _ x R), ← add_assoc]
    exact h.symm
end CountableSkeleton

end PricedGrammars

end
