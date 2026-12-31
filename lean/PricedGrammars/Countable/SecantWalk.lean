/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Countable.SecantMap

/-!
# The secant walk of a pair of solved charges

For two vectors `x`, `x'` on a countable skeleton, at a positive charge `γ` and unnormalised shares
`m`, the *secant walk* of the pair moves on the rules: from a rule `R` it draws a production `p` by
the pricing output at `x`, then stops with probability `γ(p)/γ_{x'}(p)`, or else steps to ONE of
the references `S` of `p`, each with probability `c_p(S)·x'(S)/γ_{x'}(p)`. Its kernel is the secant
map of the pair conjugated by `x'`, `K(R,S) = M(R,S)·x'(S)/x'(R)`
(`NonnegKernel.doobTransform`). When `x` and `x'` are solved charges the kernel is substochastic
with deficit `τ(R)/x'(R)` (`τ` the secant constant), and its powers at the constant one are
`(M^n x')(R)/x'(R)`.

The secant walk's path law from a rule is the chain's path law `NonnegKernel.pathLaw` of this
kernel. When the least fixed point `Γ̄` is a solved charge, at every rule and for every solved
charge `x'`, the probability that the secant walk of `(Γ̄, x')` never stops is
`1 − Γ̄(R)/x'(R)`: the solved charge is unique at a rule exactly when the secant walk of the least
against every other solved charge stops almost surely from it. Between ANY two solved charges `x`,
`x'`, with `h` the probability that the secant walk of `(x, x')` never stops and `h'` that of the
secant walk of `(x', x)`: `x/x' + h = 1 + (x/x')·h'`, that is `1 − x/x' = h − (x/x')·h'`, the
cross term `(x/x')·h'` vanishing when `x` is the least.

## Main definitions

* `PricedGrammars.CountableSkeleton.secantWalkKernel` — the kernel of the secant walk of a pair.
* `PricedGrammars.CountableSkeleton.secantWalkLaw` — the secant walk's path law from a rule.

## Main results

* `PricedGrammars.CountableSkeleton.secantWalkKernel_eq_tsum` — the kernel as the walk above: a
  production by the pricing output at `x`, then a reference by its fraction at `x'`.
* `PricedGrammars.CountableSkeleton.isSubstochastic_secantWalkKernel`,
  `PricedGrammars.CountableSkeleton.tsum_secantWalkKernel_add_secantConst_div` — at two solved
  charges the kernel is substochastic with deficit `τ/x'`.
* `PricedGrammars.CountableSkeleton.tsum_secantWalkKernel_pow` — `Σ_S K^n(R,S) = (M^n x')(R)/x'(R)`
  for `x'` positive and finite.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_neverStops_eq` — under `[Countable V]`, at two
  solved charges the secant walk never stops with probability (harmonic part of `x'`)`/x'`.
* `PricedGrammars.CountableSkeleton.iInf_tsum_secantWalkKernel_pow_chargedLfp` and
  `PricedGrammars.CountableSkeleton.secantWalkLaw_chargedLfp_neverStops_eq` — unnormalised shares,
  the least fixed point a solved charge, `x'` any solved charge: `1 − Γ̄(R)/x'(R)` is the infimum
  over `n` of `Σ_S K^n(R,S)` and (under `[Countable V]`) the probability that the secant walk of
  `(Γ̄, x')` never stops from `R`.
* `PricedGrammars.CountableSkeleton.eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero` — under
  the same hypotheses and `[Countable V]`, `x'(R) = Γ̄(R)` iff that walk stops almost surely.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_chargedLfp_reverse_neverStops_eq_zero` — the
  secant walk of `(x', Γ̄)` stops almost surely from every rule under the same hypotheses: the cross
  term vanishes.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_pair` — under `[Countable V]`, for ANY two
  solved charges: `Σ_k M^k τ` divided by `x'` (by `x`) plus the probability that the secant walk
  of `(x, x')` (of `(x', x)`) never stops is one; `x'·(1 − h) = x·(1 − h')`; and
  `x/x' + h = 1 + (x/x')·h'`.

## Modeling decisions

* **A total definition.** `secantWalkLaw` is defined at every pair of vectors: where the kernel is
  substochastic it is `NonnegKernel.pathLaw` of the kernel from the point mass at `some s`;
  elsewhere it is the point mass at the path that stops after `s`. The theorems carry their
  hypotheses and reach the path law through `secantWalkLaw_of_isSubstochastic`.
* **The cemetery.** A path is `ℕ → Option V`; `none` is the cemetery. "Never stops" is
  `∀ n, ω n ≠ none`, as for the spine's path law `CountableSkeleton.spinePathLaw`.
* **Countably many rules.** The path-law statements assume `[Countable V]`, as the chain's
  path-law theorems do; the kernel statements do not. When every rule is reachable from one rule
  the type of rules is countable (`CountableSkeleton.countable_of_forall_reach`).
* The secant walk is read from the pricing output at `x` and the fractions of `x'`; nothing here
  forms or installs a law.

## Scope

* The pair statement says nothing on when the cross term vanishes beyond the case where the lower
  vector is the least fixed point.
* Which solved charges exist (for instance the greatest fixed point under a floor) is not treated
  here; the statements hold for every solved charge there is.
* Where a path that never stops goes is not treated.

## Tags

secant walk, secant map, Doob transform, path law, least fixed point, uniqueness of the solved
charge, harmonic part, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal NonnegKernel
open MeasureTheory

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **The kernel of the secant walk** of the pair `(x, x')`: the secant map of the pair conjugated
by `x'`, `K(R,S) = M(R,S)·x'(S)/x'(R)`. The quotient is that of `[0, ∞]`, where `a/0 = ∞` at `a ≠ 0`
and `a/∞ = 0`. -/
def secantWalkKernel (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) : NonnegKernel V :=
  (G.secantMap γ m x x').doobTransform x'

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The secant walk's step**: from `R` (with `x'(R)` positive and finite), the kernel draws a
production `p` by the pricing output at `x`, then the reference `S` of `p` with probability
`c_p(S)·x'(S)/γ_{x'}(p)`. -/
theorem secantWalkKernel_eq_tsum (x x' : V → ℝ≥0∞) {R : V} (h0 : x' R ≠ 0) (ht : x' R ≠ ⊤)
    (S : V) :
    G.secantWalkKernel γ m x x' R S =
      ∑' p, G.pricingOutput γ m x R p * (G.mult R p S * x' S / G.prodCharge γ x' p) := by
  rw [secantWalkKernel, NonnegKernel.doobTransform_apply, secantMap, meanMatrix_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [secantRow, pricingOutput_apply, div_eq_mul_inv]
  calc m R p * (x R * (G.prodCharge γ x p)⁻¹) * (x' R * (G.prodCharge γ x' p)⁻¹) *
        (G.mult R p S : ℝ≥0∞) * x' S * (x' R)⁻¹
      = m R p * x R * (G.prodCharge γ x p)⁻¹ *
          ((G.mult R p S : ℝ≥0∞) * x' S * (G.prodCharge γ x' p)⁻¹) * (x' R * (x' R)⁻¹) := by
        ring
    _ = m R p * x R * (G.prodCharge γ x p)⁻¹ *
          ((G.mult R p S : ℝ≥0∞) * x' S * (G.prodCharge γ x' p)⁻¹) := by
        rw [ENNReal.mul_inv_cancel h0 ht, mul_one]

/-- At a positive charge and two solved charges the secant map of the pair is excessive at `x'`. -/
theorem isExcessive_secantMap (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') :
    (G.secantMap γ m x x').IsExcessive x' :=
  NonnegKernel.isExcessive_of_eq (secantConst_add_secantMap_smul hγ hx hx').symm

/-- At two solved charges the secant walk's kernel is substochastic. Here `γ` is a positive charge.
-/
theorem isSubstochastic_secantWalkKernel (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') :
    (G.secantWalkKernel γ m x x').IsSubstochastic :=
  (isExcessive_secantMap hγ hx hx').isSubstochastic_doobTransform

/-- **The deficit of the secant walk**: at two solved charges, from `R` the kernel's mass plus
`τ(R)/x'(R)` is one, `τ` the secant constant of the pair. Here `γ` is a positive charge. -/
theorem tsum_secantWalkKernel_add_secantConst_div (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (R : V) :
    ∑' S, G.secantWalkKernel γ m x x' R S + G.secantConst γ m x x' R / x' R = 1 :=
  NonnegKernel.tsum_doobTransform_add_div (secantConst_add_secantMap_smul hγ hx hx').symm
    (hx'.pos R).ne' (hx'.ne_top R)

/-- The `n`-th power of the secant walk's kernel has mass `(M^n x')(R)/x'(R)` from `R`, for `x'`
positive and finite at every rule. -/
theorem tsum_secantWalkKernel_pow (x : V → ℝ≥0∞) {x' : V → ℝ≥0∞} (h0 : ∀ S, x' S ≠ 0)
    (ht : ∀ S, x' S ≠ ⊤) (n : ℕ) (R : V) :
    ∑' S, (G.secantWalkKernel γ m x x' ^ n) R S =
      (G.secantMap γ m x x' ^ n • x') R / x' R :=
  NonnegKernel.tsum_doobTransform_pow h0 ht n R

variable (G) in
open Classical in
/-- **The secant walk's path law** from the rule `s`: the law on paths `ℕ → Option V` of the chain
of the secant walk's kernel started at `s`, the cemetery `none` reached when the walk stops
(`NonnegKernel.pathLaw`). It is the object named where the kernel is substochastic (at two solved
charges: `isSubstochastic_secantWalkKernel`); elsewhere it is the law of the path that stops after
its first rule. -/
def secantWalkLaw (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x x' : V → ℝ≥0∞) (s : V) : Measure (ℕ → Option V) :=
  if h : (G.secantWalkKernel γ m x x').IsSubstochastic then
    NonnegKernel.pathLaw (G.secantWalkKernel γ m x x') h (Measure.dirac (some s))
  else Measure.dirac fun n => if n = 0 then some s else none

/-- Where the kernel is substochastic, the secant walk's path law is its path law from `s`. -/
theorem secantWalkLaw_of_isSubstochastic {x x' : V → ℝ≥0∞}
    (h : (G.secantWalkKernel γ m x x').IsSubstochastic) (s : V) :
    G.secantWalkLaw γ m x x' s =
      NonnegKernel.pathLaw (G.secantWalkKernel γ m x x') h (Measure.dirac (some s)) := by
  rw [secantWalkLaw, dif_pos h]

/-- The secant walk's path law is a probability measure. -/
instance isProbabilityMeasure_secantWalkLaw (x x' : V → ℝ≥0∞) (s : V) :
    IsProbabilityMeasure (G.secantWalkLaw γ m x x' s) := by
  unfold secantWalkLaw
  split_ifs <;> infer_instance

/-- **The secant walk never stops with probability (harmonic part)`/x'`**: at two solved charges,
from `s` the secant walk of `(x, x')` never stops with probability `𝔥(s)/x'(s)`, `𝔥` the harmonic
part of `x'` under the secant map of the pair. Here `γ` is a positive charge. -/
theorem secantWalkLaw_neverStops_eq [Countable V] (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (s : V) :
    G.secantWalkLaw γ m x x' s {ω | ∀ n, ω n ≠ none} =
      (G.secantMap γ m x x').harmonicPart x' s / x' s := by
  rw [secantWalkLaw_of_isSubstochastic (isSubstochastic_secantWalkKernel hγ hx hx'),
    NonnegKernel.pathLaw_dirac_some_survives, NonnegKernel.harmonicPart_apply,
    ← NonnegKernel.iInf_tsum_doobTransform_pow (fun S => (hx'.pos S).ne') hx'.ne_top]
  simp only [NonnegKernel.smul_apply, Pi.one_apply, mul_one]
  rfl

/-- At a positive charge and two solved charges, `Σ_k M^k τ / x' + 𝔥/x' = 1` at every rule. -/
theorem potential_div_add_harmonicPart_div_secantMap (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (s : V) :
    (G.secantMap γ m x x').potential (G.secantConst γ m x x') s / x' s +
      (G.secantMap γ m x x').harmonicPart x' s / x' s = 1 :=
  NonnegKernel.potential_div_add_harmonicPart_div
    (secantConst_add_secantMap_smul hγ hx hx').symm (hx'.pos s).ne' (hx'.ne_top s)

/-- `𝔥(R)/x'(R) = 1 − Γ̄(R)/x'(R)` for the harmonic part `𝔥` of a solved charge `x'` under the
secant map of `(Γ̄, x')`, when the least fixed point `Γ̄` is a solved charge, at a positive charge
and unnormalised shares. -/
theorem harmonicPart_secantMap_div_eq (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    (G.secantMap γ m (G.chargedLfp γ m) x').harmonicPart x' R / x' R =
      1 - G.chargedLfp γ m R / x' R := by
  have h := potential_div_add_harmonicPart_div_secantMap hγ hΓ hx' R
  rw [← (chargedLfp_add_harmonicPart_secantMap hγ hm hΓ hx').1] at h
  exact ENNReal.eq_sub_of_add_eq' (by simp) (by rwa [add_comm] at h)

/-- **The gap as the secant walk's survival, in kernel form**: unnormalised shares, the least fixed
point `Γ̄` a solved charge and `x'` any solved charge; at every rule `R`, `1 − Γ̄(R)/x'(R)` is the
infimum over `n` of the mass of the `n`-th power of the kernel of the secant walk of `(Γ̄, x')`.
Here `γ` is a positive charge. -/
theorem iInf_tsum_secantWalkKernel_pow_chargedLfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    ⨅ n, ∑' S, (G.secantWalkKernel γ m (G.chargedLfp γ m) x' ^ n) R S =
      1 - G.chargedLfp γ m R / x' R := by
  rw [secantWalkKernel, NonnegKernel.iInf_tsum_doobTransform_pow (fun S => (hx'.pos S).ne')
    hx'.ne_top, harmonicPart_secantMap_div_eq hγ hm hΓ hx' R]

/-- **The gap is the probability that the secant walk never stops**: unnormalised shares, the least
fixed point `Γ̄` a solved charge and `x'` any solved charge; at every rule `R`, the secant walk of
`(Γ̄, x')` started at `R` never stops with probability `1 − Γ̄(R)/x'(R)`. So `x'(R) = Γ̄(R)` exactly
when that walk stops almost surely from `R`. Here `γ` is a positive charge. -/
theorem secantWalkLaw_chargedLfp_neverStops_eq [Countable V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    G.secantWalkLaw γ m (G.chargedLfp γ m) x' R {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / x' R := by
  rw [secantWalkLaw_neverStops_eq hγ hΓ hx', harmonicPart_secantMap_div_eq hγ hm hΓ hx' R]

/-- **Unique at a rule exactly when the secant walk stops almost surely**: unnormalised shares, the
least fixed point `Γ̄` a solved charge and `x'` any solved charge; `x'(R) = Γ̄(R)` iff the secant
walk of `(Γ̄, x')` started at `R` never stops with probability zero. Here `γ` is a positive charge.
-/
theorem eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero [Countable V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') (R : V) :
    x' R = G.chargedLfp γ m R ↔
      G.secantWalkLaw γ m (G.chargedLfp γ m) x' R {ω | ∀ n, ω n ≠ none} = 0 := by
  rw [eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero hγ hm hΓ hx' R,
    secantWalkLaw_neverStops_eq hγ hΓ hx' R, ENNReal.div_eq_zero_iff]
  exact ⟨Or.inl, fun h => h.resolve_right (hx'.ne_top R)⟩

/-- **The reverse walk against the least stops almost surely**: unnormalised shares, the least fixed
point `Γ̄` a solved charge and `x'` any solved charge; the secant walk of `(x', Γ̄)` never stops
with probability zero from every rule, so the cross term of the pair `(Γ̄, x')` vanishes. Here `γ`
is a positive charge. -/
theorem secantWalkLaw_chargedLfp_reverse_neverStops_eq_zero [Countable V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') (R : V) :
    G.secantWalkLaw γ m x' (G.chargedLfp γ m) R {ω | ∀ n, ω n ≠ none} = 0 := by
  have h2 : G.chargedLfp γ m = G.secantConst γ m (G.chargedLfp γ m) x' +
      G.secantMap γ m (G.chargedLfp γ m) x' • G.chargedLfp γ m := by
    have h := secantConst_add_secantMap_smul hγ hx' hΓ
    rw [secantConst_comm, secantMap_comm] at h
    exact h.symm
  have hzero : (G.secantMap γ m (G.chargedLfp γ m) x').harmonicPart (G.chargedLfp γ m) = 0 :=
    (NonnegKernel.harmonicPart_eq_zero_iff_tendsto (NonnegKernel.isExcessive_of_eq h2)).mpr
      (tendsto_secantMap_pow_smul_chargedLfp hγ hm hΓ hx')
  rw [secantWalkLaw_neverStops_eq hγ hx' hΓ R, secantMap_comm, hzero, Pi.zero_apply,
    ENNReal.zero_div]

/-- **Two solved charges and their two secant walks.** For ANY two solved charges `x`, `x'` and a
rule `s`, with `P = Σ_k M^k τ` the common potential under the secant map of the pair, `h` the
probability that the secant walk of `(x, x')` never stops from `s` and `h'` that of the secant walk
of `(x', x)`: `P/x' + h = 1`, `P/x + h' = 1`, `x'·(1 − h) = x·(1 − h')`, and `x/x' + h = 1 +
(x/x')·h'` (that is, `1 − x/x' = h − (x/x')·h'` with the cross term `(x/x')·h'`). Here `γ` is a
positive charge. -/
theorem secantWalkLaw_pair [Countable V] (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (s : V) :
    (G.secantMap γ m x x').potential (G.secantConst γ m x x') s / x' s +
        G.secantWalkLaw γ m x x' s {ω | ∀ n, ω n ≠ none} = 1 ∧
      (G.secantMap γ m x x').potential (G.secantConst γ m x x') s / x s +
        G.secantWalkLaw γ m x' x s {ω | ∀ n, ω n ≠ none} = 1 ∧
      x' s * (1 - G.secantWalkLaw γ m x x' s {ω | ∀ n, ω n ≠ none}) =
        x s * (1 - G.secantWalkLaw γ m x' x s {ω | ∀ n, ω n ≠ none}) ∧
      x s / x' s + G.secantWalkLaw γ m x x' s {ω | ∀ n, ω n ≠ none} =
        1 + x s / x' s * G.secantWalkLaw γ m x' x s {ω | ∀ n, ω n ≠ none} := by
  set M := G.secantMap γ m x x'
  set P := M.potential (G.secantConst γ m x x')
  have hM : G.secantMap γ m x' x = M := secantMap_comm x' x
  have hτ : G.secantConst γ m x' x = G.secantConst γ m x x' := secantConst_comm x' x
  have hh : G.secantWalkLaw γ m x x' s {ω | ∀ n, ω n ≠ none} = M.harmonicPart x' s / x' s :=
    secantWalkLaw_neverStops_eq hγ hx hx' s
  have hh' : G.secantWalkLaw γ m x' x s {ω | ∀ n, ω n ≠ none} = M.harmonicPart x s / x s := by
    rw [secantWalkLaw_neverStops_eq hγ hx' hx s, hM]
  have ha : P s / x' s + M.harmonicPart x' s / x' s = 1 :=
    potential_div_add_harmonicPart_div_secantMap hγ hx hx' s
  have hb : P s / x s + M.harmonicPart x s / x s = 1 := by
    have h := potential_div_add_harmonicPart_div_secantMap hγ hx' hx s
    rwa [hM, hτ] at h
  have hX0 : x s ≠ 0 := (hx.pos s).ne'
  have hXt : x s ≠ ⊤ := hx.ne_top s
  have hY0 : x' s ≠ 0 := (hx'.pos s).ne'
  have hYt : x' s ≠ ⊤ := hx'.ne_top s
  -- `y·(P/y) = P` for a positive finite `y`
  have hcancel : ∀ y : ℝ≥0∞, y ≠ 0 → y ≠ ⊤ → y * (P s / y) = P s := fun y h0 ht =>
    ENNReal.mul_div_cancel h0 ht
  have hPa : 1 - M.harmonicPart x' s / x' s = P s / x' s :=
    ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top (ha ▸ le_add_self))
      (by rw [add_comm] at ha; exact ha.symm)
  have hPb : 1 - M.harmonicPart x s / x s = P s / x s :=
    ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top (hb ▸ le_add_self))
      (by rw [add_comm] at hb; exact hb.symm)
  refine ⟨hh ▸ ha, hh' ▸ hb, ?_, ?_⟩
  · rw [hh, hh', hPa, hPb, hcancel _ hY0 hYt, hcancel _ hX0 hXt]
  · -- `x = P + 𝔥_x` and `x/x' = P/x' + (x/x')·(𝔥_x/x)`
    have hdec : P s + M.harmonicPart x s = x s :=
      congrFun (potential_add_harmonicPart_secantMap_pair hγ hx hx').1 s
    have hsplit : x s / x' s = P s / x' s + x s / x' s * (M.harmonicPart x s / x s) := by
      have e : x s / x' s * (M.harmonicPart x s / x s) = M.harmonicPart x s / x' s := by
        simp only [div_eq_mul_inv]
        calc x s * (x' s)⁻¹ * (M.harmonicPart x s * (x s)⁻¹)
            = M.harmonicPart x s * (x' s)⁻¹ * (x s * (x s)⁻¹) := by ring
          _ = M.harmonicPart x s * (x' s)⁻¹ := by
              rw [ENNReal.mul_inv_cancel hX0 hXt, mul_one]
      rw [e, ← ENNReal.add_div, hdec]
    rw [hh, hh']
    conv_lhs => rw [hsplit]
    rw [add_right_comm, ha]

end CountableSkeleton

end PricedGrammars
