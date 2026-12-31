/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Solver.BracketMomentEnclosure
import PricedGrammars.Solver.ChargedBracketEnclosure

/-!
# The pressure enclosed by the powered matrices of a bracket

At an admissible grammar `(G, s, γ)` with share vector `m` and solved charges `Γ̄`, the pricing
output `P = pricingOutput γ m Γ` has the powered transfer matrix `M_β(R, S) = Σ_p P(p∣R)^β·c_p(S)`.
A bracket `0 ≤ y ≤ Γ̄ ≤ x` of the solved charges gives the lower and upper bracket rows
`bracketLower γ m y x ≤ P ≤ bracketUpper γ m y x`; raised to `β ≥ 0` they give matrices
`M̲_β ≤ M_β ≤ M̄_β` entrywise. This module reads the pressure `𝒫(β)` of `P` (the growth rate of
the stratum sums, an extended real) between the logarithms of the radii of these two matrices.

## Main results

* `Skeleton.pressure_pricingOutput_eq_log_realRadius` — at an admissible grammar, on the path
  class (every production below `s` carries at most one reference) and at `β ≥ 0`,
  `𝒫(β) = log ρ(M_β)` with `log 0 = ⊥`; both the cyclic and the acyclic reach are covered.
* `Skeleton.tendsto_log_realRadius_bracketRows_of_width` — at an admissible grammar, on the path
  class and at `β ≥ 0`, along brackets `y_k ≤ Γ̄ ≤ x_k` with `x_k − y_k → 0` both `log ρ(M̲_β)` and
  `log ρ(M̄_β)` tend to `𝒫(β)`.
* `Skeleton.certifiedPressure_enclosure` — at an admissible grammar and a bracket
  `0 ≤ y ≤ Γ̄ ≤ x`: the entrywise sandwich `M̲_β ≤ M_β ≤ M̄_β` for `β ≥ 0`; on the path class the
  enclosure `log ρ(M̲_β) ≤ 𝒫(β) ≤ log ρ(M̄_β)`, its convergence to `𝒫(β)` along any sequence of
  brackets whose width tends to `0`, and the enclosure of the size decay rate `r = −𝒫(1)`; and,
  with no path-class hypothesis, when the mean matrix is irreducible and some production carries
  at least two references, the strict bound `r < −log ρ(M̲_1)`.

## Modeling decisions

* The ends are read in `EReal` through `ENNReal.log ∘ ENNReal.ofReal` of the real radius, so a
  zero radius gives `⊥`; the pressure is the extended pressure `Skeleton.pressure`, which is
  `⊥` when no cyclic component is reachable. No guard on the radius is needed.
* The bracket rows are the pricing coordinates' own enclosures of the output: they are computed
  from the charge, the shares and the two states, and are not laws (their rows need not sum to
  one).
* Admissibility supplies everything standing: productivity, every rule reachable from the
  start (so the rules below `s` are all rules and block radii on them are full radii), and a
  positive charge, which makes the pricing output strictly positive.
* Three matrix facts come from other modules: monotonicity of the powered transfer matrix in
  nonnegative rows (`Skeleton.poweredMatrix_le_poweredMatrix_of_le` of `PoweredSums`), and,
  when every rule is reachable from `s`, the full radius on the rules below `s` and the zero radius
  of an acyclic reach (`Skeleton.componentRadius_downClosure_of_isPreconditioned`,
  `Skeleton.realRadius_poweredMatrix_eq_zero_of_isAcyclicBelow`, both of
  `ReachAcyclicDerivations`).

## Scope

* The enclosure and its convergence are stated on the path class only; off it the pressure is
  not identified with a radius here, and only the strict one-sided bound of the last clause is
  given (under irreducibility of the mean matrix and a branching production).
* The convergence clause is a limit statement along a sequence; no rate is given.
* The strict bound `r < −log ρ(M̲_1)` is an upper bound, not an enclosure.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable [DecidableEq V]

/-- **The pressure on the path class is the logarithm of the radius**, at an admissible grammar and
a nonnegative order: `𝒫(β) = log ρ(M_β)` for the powered transfer matrix of the pricing output, with
`log 0 = ⊥` covering a reach without cyclic component. Here `m` is a share vector and `Γ` a
nonnegative fixed point of the charged operator at `γ` and `m`. -/
theorem pressure_pricingOutput_eq_log_realRadius {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hpath : Condensation.IsPathClassFrom G s) {β : ℝ}
    (hβ : 0 ≤ β) :
    G.pressure (G.pricingOutput γ m Γ) s β =
      ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.pricingOutput γ m Γ) β)))
          := by
  have hγ : G.IsPositiveCharge γ := hadm.charge_pos
  have hQpos := UnnormalizedSharePricing.pricingOutput_pos hγ hm.1 hΓ
  by_cases hac : Condensation.IsAcyclicBelow G s
  · have : Nonempty (G.Production s) := Fintype.card_pos_iff.mp (G.n_pos s)
    have : Nonempty ((R : V) × G.Production R) := ⟨⟨s, Classical.arbitrary _⟩⟩
    have hdrawn : Skeleton.IsDrawnRows G (G.pricingOutput γ m Γ) :=
      Or.inl ⟨⟨γ, m, Γ, hγ, hm, hΓ⟩, rfl⟩
    rw [((G.pressure_eq_bot_iff_isAcyclicBelow hdrawn s).2 hac β),
      realRadius_poweredMatrix_eq_zero_of_isAcyclicBelow hadm.preconditioned hac
        (fun R p => (hQpos R p).le) β, ENNReal.ofReal_zero, ENNReal.log_zero]
  · have hpos := PathClassPressure.componentRadius_pos_of_not_isAcyclicBelow hQpos β hac
    rw [PathClassPressure.pressure_eq_log_componentRadius hadm.productive hQpos hβ
      hpath hpos]
    rw [componentRadius_downClosure_of_isPreconditioned hadm.preconditioned] at hpos ⊢
    rw [ENNReal.log_ofReal_of_pos hpos]

/-- **The log-radii of the bracket matrices converge to the pressure as the bracket closes**, on the
path class. At an admissible grammar, a share vector, a nonnegative fixed point `Γ` and an order
`β ≥ 0`, let `yk k ≤ Γ ≤ xk k` with `xk k − yk k → 0`. Then the logarithms of the radii of the
powered matrices of the lower and of the upper bracket rows both tend to the pressure `𝒫(β)` of the
pricing output. -/
theorem tendsto_log_realRadius_bracketRows_of_width {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hpath : Condensation.IsPathClassFrom G s) {β : ℝ}
    (hβ : 0 ≤ β) {yk xk : ℕ → V → ℝ} (hykΓ : ∀ (k : ℕ) (R : V), yk k R ≤ Γ R)
    (hΓxk : ∀ (k : ℕ) (R : V), Γ R ≤ xk k R)
    (hwidth : Tendsto (fun k => fun R => xk k R - yk k R) atTop (𝓝 0)) :
    Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
        (G.poweredMatrix (G.bracketLower γ m (yk k) (xk k)) β)))) atTop
        (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β)) ∧
      Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
        (G.poweredMatrix (G.bracketUpper γ m (yk k) (xk k)) β)))) atTop
        (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β)) := by
  have : Nonempty V := ⟨s⟩
  have hγ : G.IsPositiveCharge γ := hadm.charge_pos
  set Q := G.pricingOutput γ m Γ with hQdef
  have hQpos : ∀ R (p : G.Production R), 0 < Q R p :=
    UnnormalizedSharePricing.pricingOutput_pos hγ hm.1 hΓ
  have hwid : ∀ R, Tendsto (fun k => xk k R - yk k R) atTop (𝓝 0) := fun R =>
    tendsto_pi_nhds.1 hwidth R
  have hyl : ∀ R, Tendsto (fun k => yk k R) atTop (𝓝 (Γ R)) := by
    intro R
    have h0 : Tendsto (fun k => Γ R - yk k R) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hwid R)
        (fun k => sub_nonneg.2 (hykΓ k R)) (fun k => by linarith [hΓxk k R])
    have := (tendsto_const_nhds (x := Γ R)).sub h0
    simpa using this
  have hxl : ∀ R, Tendsto (fun k => xk k R) atTop (𝓝 (Γ R)) := by
    intro R
    have h0 : Tendsto (fun k => xk k R - Γ R) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hwid R)
        (fun k => sub_nonneg.2 (hΓxk k R)) (fun k => by linarith [hykΓ k R])
    have := h0.add (tendsto_const_nhds (x := Γ R))
    simpa using this
  have hden : ∀ R (p : G.Production R), (G.n R : ℝ) * G.prodCharge γ Γ p ≠ 0 := by
    intro R p h
    have := hQpos R p
    rw [hQdef, pricingOutput_apply, h, div_zero] at this
    exact lt_irrefl _ this
  have hrow : ∀ (B : (ℕ → G.ProdFun)),
      (∀ R (p : G.Production R), Tendsto (fun k => B k R p) atTop (𝓝 (Q R p))) →
      Tendsto (fun k => ENNReal.log (ENNReal.ofReal
        (Matrix.realRadius (G.poweredMatrix (B k) β)))) atTop (𝓝 (G.pressure Q s β)) := by
    intro B hB
    rw [pressure_pricingOutput_eq_log_realRadius hadm hm hΓ hpath hβ]
    have hent : ∀ i j : V, Tendsto (fun k => G.poweredMatrix (B k) β i j) atTop
        (𝓝 (G.poweredMatrix Q β i j)) := by
      intro i j
      simp only [poweredMatrix_apply]
      exact tendsto_finsetSum _ fun p _ =>
        ((hB i p).rpow_const (Or.inr hβ)).mul_const _
    have hrad := Matrix.tendsto_toReal_spectralRadius_of_tendsto_entries hent
    exact ((ENNReal.continuous_log.comp ENNReal.continuous_ofReal).tendsto _).comp hrad
  refine ⟨hrow _ fun R p => ?_, hrow _ fun R p => ?_⟩
  · simp only [bracketLower_apply]
    rw [hQdef, pricingOutput_apply]
    exact (tendsto_const_nhds.mul (hyl R)).div
      (tendsto_const_nhds.mul (tendsto_prodCharge γ hxl p)) (hden R p)
  · simp only [bracketUpper_apply]
    rw [hQdef, pricingOutput_apply]
    exact (tendsto_const_nhds.mul (hxl R)).div
      (tendsto_const_nhds.mul (tendsto_prodCharge γ hyl p)) (hden R p)

/-- **The pressure enclosed by the powered matrices of a bracket.** At an admissible grammar, a
share vector, its solved charges `Γ` and a bracket `0 ≤ y ≤ Γ ≤ x`: the powered matrices of the
bracket rows sandwich that of the pricing output at every order `β ≥ 0`; on the path class their
log-radii enclose the pressure `𝒫(β)`, the enclosure converges to `𝒫(β)` as the bracket width
tends to `0`, and the size decay rate `r` is enclosed; with an irreducible mean matrix and a
branching production, `−log ρ(M̲_1)` is a strict upper bound on `r`. -/
theorem certifiedPressure_enclosure (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (x y : V → ℝ) (hy : IsTrialState y)
    (hyΓ : ∀ R, y R ≤ Γ R) (hΓx : ∀ R, Γ R ≤ x R) :
    (∀ β : ℝ, 0 ≤ β → ∀ R S : V,
      G.poweredMatrix (G.bracketLower γ m y x) β R S ≤
          G.poweredMatrix (G.pricingOutput γ m Γ) β R S ∧
        G.poweredMatrix (G.pricingOutput γ m Γ) β R S ≤
          G.poweredMatrix (G.bracketUpper γ m y x) β R S) ∧
    (Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
      ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) β)))
          ≤
          G.pressure (G.pricingOutput γ m Γ) s β ∧
        G.pressure (G.pricingOutput γ m Γ) s β ≤
          ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketUpper γ m y x)
              β)))) ∧
    (Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
      ∀ yk xk : ℕ → V → ℝ, (∀ k, IsTrialState (yk k)) → (∀ (k : ℕ) (R : V), yk k R ≤ Γ R) →
        (∀ (k : ℕ) (R : V), Γ R ≤ xk k R) →
        Tendsto (fun k => fun R => xk k R - yk k R) atTop (𝓝 0) →
        Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
            (G.poweredMatrix (G.bracketLower γ m (yk k) (xk k)) β)))) atTop
            (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β)) ∧
          Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
            (G.poweredMatrix (G.bracketUpper γ m (yk k) (xk k)) β)))) atTop
            (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β))) ∧
    (Condensation.IsPathClassFrom G s →
      -ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketUpper γ m y x) 1)))
          ≤
          G.sizeDecayRate (G.pricingOutput γ m Γ) s ∧
        G.sizeDecayRate (G.pricingOutput γ m Γ) s ≤
          -ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x)
              1)))) ∧
    ((G.meanMat γ m Γ).IsIrreducible →
      (∃ (R : V) (p : G.Production R), 2 ≤ ∑ S : V, G.mult R p S) →
      G.sizeDecayRate (G.pricingOutput γ m Γ) s <
        -ENNReal.log (ENNReal.ofReal
          (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) 1)))) := by
  have : Nonempty V := ⟨s⟩
  have hγ : G.IsPositiveCharge γ := hadm.charge_pos
  have hpre := hadm.preconditioned
  set Q := G.pricingOutput γ m Γ with hQdef
  have hQpos : ∀ R (p : G.Production R), 0 < Q R p :=
    UnnormalizedSharePricing.pricingOutput_pos hγ hm.1 hΓ
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  -- the logarithm of the radius, read in `EReal`
  set L : ℝ → EReal := fun t => ENNReal.log (ENNReal.ofReal t) with hL
  have hLmono : Monotone L := fun a b hab =>
    ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hab)
  -- the bracket rows are nonnegative and sandwich the output
  have hrows : ∀ y' x' : V → ℝ, IsTrialState y' → (∀ R, y' R ≤ Γ R) → (∀ R, Γ R ≤ x' R) →
      (∀ R (p : G.Production R), 0 ≤ G.bracketLower γ m y' x' R p) ∧
      (∀ R (p : G.Production R), G.bracketLower γ m y' x' R p ≤ Q R p) ∧
      (∀ R (p : G.Production R), Q R p ≤ G.bracketUpper γ m y' x' R p) := by
    intro y' x' hy' hyΓ' hΓx'
    have hx0 : ∀ S, 0 ≤ x' S := fun S => (hy' S).trans ((hyΓ' S).trans (hΓx' S))
    refine ⟨fun R p => ?_, fun R p => G.bracketLower_le_pricingOutput hγ hm.1 hy' hyΓ' hΓx' R p,
      fun R p => G.pricingOutput_le_bracketUpper hγ hm.1 hy' hyΓ' hΓx' R p⟩
    rw [bracketLower_apply]
    exact div_nonneg (mul_nonneg (hm.1 R p).le (hy' R))
      (mul_nonneg (Nat.cast_nonneg _) (prodCharge_pos_of_pos_charge hγ hx0 p).le)
  obtain ⟨hlo0, hlo, hhi⟩ := hrows y x hy hyΓ hΓx
  have hsand : ∀ β : ℝ, 0 ≤ β → ∀ R S : V,
      G.poweredMatrix (G.bracketLower γ m y x) β R S ≤ G.poweredMatrix Q β R S ∧
        G.poweredMatrix Q β R S ≤ G.poweredMatrix (G.bracketUpper γ m y x) β R S :=
    fun β hβ R S => ⟨poweredMatrix_le_poweredMatrix_of_le hlo0 hlo hβ R S,
      poweredMatrix_le_poweredMatrix_of_le hQ0 hhi hβ R S⟩
  have hencl : Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
      L (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) β)) ≤ G.pressure Q s β ∧
        G.pressure Q s β ≤ L (Matrix.realRadius (G.poweredMatrix (G.bracketUpper γ m y x) β)) := by
    intro hpath β hβ
    rw [pressure_pricingOutput_eq_log_realRadius hadm hm hΓ hpath hβ]
    exact ⟨hLmono (Matrix.realRadius_mono (SingleReferenceStrata.poweredMatrix_nonneg hlo0 β)
        fun i j => (hsand β hβ i j).1),
      hLmono (Matrix.realRadius_mono (SingleReferenceStrata.poweredMatrix_nonneg hQ0 β)
        fun i j => (hsand β hβ i j).2)⟩
  refine ⟨hsand, hencl, ?_, ?_, ?_⟩
  · -- convergence as the bracket closes
    intro hpath β hβ yk xk _ hykΓ hΓxk hwidth
    exact tendsto_log_realRadius_bracketRows_of_width hadm hm hΓ hpath hβ hykΓ hΓxk hwidth
  · -- the size decay rate on the path class
    intro hpath
    obtain ⟨h1, h2⟩ := hencl hpath 1 zero_le_one
    rw [sizeDecayRate_eq]
    exact ⟨EReal.neg_le_neg_iff.2 h2, EReal.neg_le_neg_iff.2 h1⟩
  · -- the strict bound on an irreducible branching reach
    intro hirr hbr
    have hdrawn : Skeleton.IsDrawnRows G Q := Or.inl ⟨⟨γ, m, Γ, hγ, hm, hΓ⟩, rfl⟩
    have hsc : (G.meanMatrix Q).StronglyConnectedOn ↑(Condensation.downClosure G s) := by
      rw [coe_downClosure_eq_univ_of_isPreconditioned hpre]
      exact (Matrix.isIrreducible_iff_stronglyConnectedOn_univ
        (fun i j => Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 i p) (Nat.cast_nonneg _))).1
        hirr
    have hbr' : ∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, 2 ≤ ∑ T, G.mult R p T
        := by
      obtain ⟨R, p, hp⟩ := hbr
      exact ⟨R, (G.mem_reachSet_iff_mem_downClosure s R).1 ((G.mem_reachSet).2 (hpre R)), p, hp⟩
    have hgap := BranchingGap.log_componentRadius_lt_pressure hadm.productive hdrawn
      hsc hbr'
    rw [componentRadius_downClosure_of_isPreconditioned hpre, ← poweredMatrix_one] at hgap
    have hle : L (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) 1)) ≤
        ((Real.log (Matrix.realRadius (G.poweredMatrix Q 1)) : ℝ) : EReal) := by
      refine (hLmono (Matrix.realRadius_mono (SingleReferenceStrata.poweredMatrix_nonneg hlo0 1)
        fun i j => (hsand 1 zero_le_one i j).1)).trans ?_
      simp only [hL, ENNReal.log_ofReal]
      split_ifs
      · exact bot_le
      · exact le_rfl
    rw [sizeDecayRate_eq]
    exact (EReal.neg_lt_neg_iff.2 hgap).trans_le (EReal.neg_le_neg_iff.2 hle)

end Skeleton

end PricedGrammars
