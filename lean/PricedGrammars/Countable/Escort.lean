/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.NamedLaw

/-!
# The escort of a law on a countable skeleton at an order at least one

For a law `P` on a countable skeleton and an order `β`, the *powered sums* are
`Y_β(R) = Σ_τ P(τ)^β` over the finite derivations from `R`, the *escort* from `R` is
`P_β(τ) = P(τ)^β / Y_β(R)`, and its *rows* are `Q_β(p|R) = P(p|R)^β·Π_S Y_β(S)^{c_p(S)} / Y_β(R)`,
the named law of the weights `P(p|R)^β`. These are formulas reading the law; no row of it is
changed. At every order `β ≥ 1` this module proves, on every productive countable skeleton with no
finiteness of rows or rules and for a strictly positive law: `0 < Y_β ≤ 1`; the rows `Q_β` are
proper and strictly positive, the law they generate finishes and gives every finite derivation its
escort mass; and its expected charge is at most `Γ̄^γ_P / Y_β`, since `P(τ)^β ≤ P(τ)`. So the laws
of finite expected charge are closed under escorts at orders at least one.

## Main definitions

* `CountableSkeleton.poweredSum` — the powered sums `Y_β`.
* `CountableSkeleton.escortLaw` — the escort `P_β` from a rule, a mass on the finite derivations.
* `CountableSkeleton.escortRows` — the rows `Q_β`.

## Main results

* `CountableSkeleton.poweredSum_le_one` — `Y_β(R) ≤ 1` for a law at `β ≥ 1`; every rule.
* `CountableSkeleton.poweredSum_pos` — `0 < Y_β(R)` for a strictly positive law at a productive
  rule; every order.
* `CountableSkeleton.tsum_escortRows`, `CountableSkeleton.escortRows_pos` — for a strictly positive
  law on a productive skeleton and `β ≥ 1` the rows `Q_β` are proper and strictly positive.
* `CountableSkeleton.derivMass_escortRows`, `CountableSkeleton.isFinishing_escortRows` — under the
  same hypotheses the law the rows generate gives each finite derivation from `R` the mass
  `P_β(τ)` and finishes from every rule.
* `CountableSkeleton.tsum_escortLaw_mul_accumulatedCharge_le` — `𝔼_{P_β}[Γ] ≤ 𝔼_P[Γ] / Y_β(R)`,
  the expectations taken over the finite derivations; any law, `β ≥ 1`, any charge.
* `CountableSkeleton.expectedCharge_escortRows_le` — for a strictly positive law on a
  productive skeleton and `β ≥ 1`, `Γ̄^γ_{Q_β}(R) ≤ Γ̄^γ_P(R) / Y_β(R)`; any charge.
* `CountableSkeleton.exists_mem_lawsOfFiniteExpectedCharge_escortRows` — on a productive skeleton,
  for `P` strictly positive of finite expected charge and `β ≥ 1`, the rows `Q_β` form a law of
  finite expected charge: `Q_β ∈ Lfc_γ`; any charge.

## Modeling decisions

* **Powers in `[0, ∞]`.** `P(p|R)^β` is `ENNReal.rpow`; the headlines read it on strictly
  positive laws.
* **The powered sums are a tree total.** `Y_β` is defined as the series over derivations, as
  stated; for `β ≥ 0` it equals the tree total of the weights `P(p|R)^β`
  (`CountableSkeleton.poweredSum_eq_extinctionVector`), so `Q_β` is their named law
  (`CountableSkeleton.escortRows_eq`).
* **Expectations over finite derivations**, as for the geometric mixture: `𝔼_P[Γ]` is the series
  `Σ_τ P(τ)·Γ(τ)`, at most `Γ̄^γ_P`.
* **Productive.** Every rule is assumed productive where the rows must be proper at every rule.

## Scope

That the rows `Q_β` form a law, and the charge bound, are proved only at orders `β ≥ 1`: below one
`Y_β` can be infinite (`CountableSkeleton.HeavyTerminalProductionsWitness.poweredSum_lawA_eq_top`),
and the escort's abscissa of convergence is not studied here. The share vector that prices to `Q_β`
and its read-off are not treated here.

## Tags

countable skeleton, escort, powered sum, named law, expected charge, finite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The powered sums** `Y_β(R) = Σ_τ P(τ)^β` over the finite derivations from `R`, `P(τ)` the
mass of `τ`. -/
def poweredSum (P : ∀ R, G.Production R → ℝ≥0∞) (β : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, G.derivMass P τ ^ β

/-- **The escort** from `R` at order `β`: the mass `P_β(τ) = P(τ)^β / Y_β(R)` of a finite
derivation from `R`. A law named by a formula on whole derivations. The quotient is in `[0, ∞]`:
`0/0` and `a/∞` read `0`. -/
def escortLaw (P : ∀ R, G.Production R → ℝ≥0∞) (β : ℝ) (R : V) (τ : G.Derivation R) : ℝ≥0∞ :=
  G.derivMass P τ ^ β / G.poweredSum P β R

/-- **The rows of the escort** `Q_β(p|R) = P(p|R)^β·Π_S Y_β(S)^{c_p(S)} / Y_β(R)`: the named law of
the weights `P(p|R)^β`. The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def escortRows (P : ∀ R, G.Production R → ℝ≥0∞) (β : ℝ) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => P R p ^ β * ((G.mult R p).prod fun S k => G.poweredSum P β S ^ k) /
    G.poweredSum P β R

variable {G}

/-- **The powered sums are the tree total of the powered weights** at a nonnegative order. -/
theorem poweredSum_eq_extinctionVector (P : ∀ R, G.Production R → ℝ≥0∞) {β : ℝ} (hβ : 0 ≤ β) :
    G.poweredSum P β = G.extinctionVector (fun R p => P R p ^ β) := by
  funext R
  rw [← tsum_derivMass]
  exact tsum_congr fun τ => (derivMass_rpow P hβ τ).symm

/-- **The rows of the escort are the named-law rows of the powered weights** at a nonnegative order.
-/
theorem escortRows_eq (P : ∀ R, G.Production R → ℝ≥0∞) {β : ℝ} (hβ : 0 ≤ β) :
    G.escortRows P β = G.extinctionDualRows (fun R p => P R p ^ β) := by
  funext R p
  rw [escortRows, extinctionDualRows_apply, poweredSum_eq_extinctionVector P hβ]

/-- **The powered sums of a law are at most one** at every order `β ≥ 1`: `P(τ)^β ≤ P(τ)`,
summed. -/
theorem poweredSum_le_one (P : G.ProperLaw) {β : ℝ} (hβ : 1 ≤ β) (R : V) :
    G.poweredSum P.rows β R ≤ 1 :=
  (ENNReal.tsum_le_tsum fun τ => ENNReal.rpow_le_self_of_le_one (derivMass_le_one P τ) hβ).trans
    (tsum_derivMass_le_one P R)

/-- **The powered sums of a strictly positive law are positive** at a productive rule, at every
order. -/
theorem poweredSum_pos {P : G.ProperLaw} (hP : IsPositiveLaw P) (β : ℝ) {R : V}
    (hR : G.IsProductive R) : 0 < G.poweredSum P.rows β R := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hR
  exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (derivMass_ne_zero (fun R p => (hP R p).ne') τ))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one P τ))).trans_le (ENNReal.le_tsum τ)

/-- The tree total of the powered weights of a strictly positive law on a productive skeleton is
nonzero at every rule, at a nonnegative order. -/
theorem extinctionVector_rpow_ne_zero {P : G.ProperLaw} (hP : IsPositiveLaw P)
    (hG : G.Productive) {β : ℝ} (hβ : 0 ≤ β) (R : V) :
    G.extinctionVector (fun R p => P.rows R p ^ β) R ≠ 0 := by
  rw [← poweredSum_eq_extinctionVector _ hβ]
  exact (poweredSum_pos hP β (hG R)).ne'

/-- The tree total of the powered weights of a law at an order `β ≥ 1` is finite at every
rule. -/
theorem extinctionVector_rpow_ne_top (P : G.ProperLaw) {β : ℝ} (hβ : 1 ≤ β) (R : V) :
    G.extinctionVector (fun R p => P.rows R p ^ β) R ≠ ⊤ := by
  rw [← poweredSum_eq_extinctionVector _ (zero_le_one.trans hβ)]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (poweredSum_le_one P hβ R)

/-- **The rows of the escort are proper**: for a strictly positive law on a productive skeleton
and `β ≥ 1` they sum to one at every rule. -/
theorem tsum_escortRows {P : G.ProperLaw} (hP : IsPositiveLaw P) (hG : G.Productive) {β : ℝ}
    (hβ : 1 ≤ β) (R : V) : ∑' p, G.escortRows P.rows β R p = 1 := by
  rw [escortRows_eq _ (zero_le_one.trans hβ)]
  exact tsum_extinctionDualRows (extinctionVector_rpow_ne_zero hP hG (zero_le_one.trans hβ) R)
    (extinctionVector_rpow_ne_top P hβ R)

/-- **The rows of the escort are strictly positive** for a strictly positive law on a productive
skeleton and `β ≥ 1`. -/
theorem escortRows_pos {P : G.ProperLaw} (hP : IsPositiveLaw P) (hG : G.Productive) {β : ℝ}
    (hβ : 1 ≤ β) (R : V) (p : G.Production R) : 0 < G.escortRows P.rows β R p := by
  have h := isPositiveLaw_namedLaw (fun R p => P.rows R p ^ β)
    (extinctionVector_rpow_ne_zero hP hG (zero_le_one.trans hβ)) (extinctionVector_rpow_ne_top P hβ)
    (fun R p => (ENNReal.rpow_pos (hP R p) (PMF.apply_ne_top _ _)).ne') R p
  rwa [escortRows_eq _ (zero_le_one.trans hβ)]

/-- **The law the rows generate is the escort**: for a strictly positive law on a productive
skeleton and `β ≥ 1`, the mass of every finite derivation `τ` from `R` under `Q_β` is
`P_β(τ) = P(τ)^β / Y_β(R)`. -/
theorem derivMass_escortRows {P : G.ProperLaw} (hP : IsPositiveLaw P) (hG : G.Productive)
    {β : ℝ} (hβ : 1 ≤ β) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.escortRows P.rows β) τ = G.escortLaw P.rows β R τ := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  rw [escortRows_eq _ hβ0, derivMass_extinctionDualRows _
    (extinctionVector_rpow_ne_zero hP hG hβ0) (extinctionVector_rpow_ne_top P hβ),
    derivMass_rpow _ hβ0, ← poweredSum_eq_extinctionVector _ hβ0, escortLaw]

/-- **The law the rows of the escort generate finishes** from every rule, for a strictly positive
law on a productive skeleton and `β ≥ 1`. -/
theorem isFinishing_escortRows {P : G.ProperLaw} (hP : IsPositiveLaw P) (hG : G.Productive)
    {β : ℝ} (hβ : 1 ≤ β) : G.IsFinishing (G.escortRows P.rows β) := by
  rw [escortRows_eq _ (zero_le_one.trans hβ)]
  exact isFinishing_extinctionDualRows _
    (extinctionVector_rpow_ne_zero hP hG (zero_le_one.trans hβ)) (extinctionVector_rpow_ne_top P hβ)

/-- **The expected charge of the escort**: `𝔼_{P_β}[Γ] ≤ 𝔼_P[Γ] / Y_β(R)`, each
expectation a series over the finite derivations from `R`; any law, any charge, `β ≥ 1`. -/
theorem tsum_escortLaw_mul_accumulatedCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    (P : G.ProperLaw) {β : ℝ} (hβ : 1 ≤ β) (R : V) :
    ∑' τ : G.Derivation R, G.escortLaw P.rows β R τ * τ.accumulatedCharge γ ≤
      (∑' τ : G.Derivation R, G.derivMass P.rows τ * τ.accumulatedCharge γ) /
        G.poweredSum P.rows β R := by
  simp_rw [escortLaw, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  calc G.derivMass P.rows τ ^ β * (G.poweredSum P.rows β R)⁻¹ * τ.accumulatedCharge γ
      = G.derivMass P.rows τ ^ β * τ.accumulatedCharge γ * (G.poweredSum P.rows β R)⁻¹ := by
        ring
    _ ≤ G.derivMass P.rows τ * τ.accumulatedCharge γ * (G.poweredSum P.rows β R)⁻¹ := by
        gcongr
        exact ENNReal.rpow_le_self_of_le_one (derivMass_le_one P τ) hβ

/-- **The expected charge of the escort**: for a strictly positive law on a productive skeleton
and `β ≥ 1`, `Γ̄^γ_{Q_β}(R) ≤ Γ̄^γ_P(R) / Y_β(R)` at every rule; any charge. -/
theorem expectedCharge_escortRows_le (γ : ∀ R, G.Production R → ℝ≥0) {P : G.ProperLaw}
    (hP : IsPositiveLaw P) (hG : G.Productive) {β : ℝ} (hβ : 1 ≤ β) (R : V) :
    G.expectedCharge γ (G.escortRows P.rows β) R ≤
      G.expectedCharge γ P.rows R / G.poweredSum P.rows β R := by
  have hq : G.extinctionVector (G.escortRows P.rows β) R = 1 :=
    congrFun (isFinishing_escortRows hP hG hβ) R
  let L : G.ProperLaw := ⟨fun R => ⟨G.escortRows P.rows β R,
    ENNReal.summable.hasSum_iff.mpr (tsum_escortRows hP hG hβ R)⟩⟩
  have hLrows : L.rows = G.escortRows P.rows β := rfl
  rw [← hLrows] at hq ⊢
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ L hq, hLrows]
  simp_rw [derivMass_escortRows hP hG hβ]
  refine (tsum_escortLaw_mul_accumulatedCharge_le γ P hβ R).trans ?_
  gcongr
  exact tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one P) R

/-- **The laws of finite expected charge are closed under escorts at orders at least one**: on a
productive skeleton, for a strictly positive law of finite expected charge and `β ≥ 1`, the rows
`Q_β` form a strictly positive law of finite expected charge (`Q_β ∈ Lfc_γ`); any charge. -/
theorem exists_mem_lawsOfFiniteExpectedCharge_escortRows (γ : ∀ R, G.Production R → ℝ≥0)
    (hG : G.Productive) {P : G.ProperLaw} (hP : P ∈ G.lawsOfFiniteExpectedCharge γ) {β : ℝ}
    (hβ : 1 ≤ β) :
    ∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.escortRows P.rows β := by
  refine ⟨⟨fun R => ⟨G.escortRows P.rows β R,
    ENNReal.summable.hasSum_iff.mpr (tsum_escortRows hP.1 hG hβ R)⟩⟩,
    ⟨fun R p => escortRows_pos hP.1 hG hβ R p, fun R => ?_⟩, rfl⟩
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (hP.2 R) (poweredSum_pos hP.1 β (hG R)).ne')
    (expectedCharge_escortRows_le γ hP.1 hG hβ R)

end CountableSkeleton

end PricedGrammars

end
