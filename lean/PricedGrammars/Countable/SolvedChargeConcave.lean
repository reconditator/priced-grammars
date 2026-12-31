/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Function
public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.PricingMap

/-!
# The solved charge is concave in the charge

On a countable skeleton, at shares `m` with `0 < m_p < ∞` at every production, the production
charge `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` is linear in the charge `γ` and the vector
`x` jointly, and the charged operator `Φ_γ(x)(R)`, a share-weighted harmonic mean of these, is
jointly concave. Concavity passes to every iterate `Φ_γ^n(0)` (the map is monotone in the vector)
and to the least fixed point `Γ̄_γ`, which is therefore concave in the charge: for all `a, b ≥ 0`,
`a Γ̄_γ + b Γ̄_{γ′} ≤ Γ̄_{aγ + bγ′}` at every rule, in `[0, ∞]`. No charge floor and no positive
rule floor is used: the least fixed point is reached by induction over the fixed-point lattice,
not as the supremum of the iterates.

## Main results

At unnormalised shares (`CountableSkeleton.IsUnnormalizedShares`), every charge, all `a, b ≥ 0`:
* `CountableSkeleton.chargedPhiAtShares_concave_joint` —
  `a Φ_γ(x) + b Φ_{γ′}(y) ≤ Φ_{aγ + bγ′}(a x + b y)` at every pair of vectors of `[0, ∞]^V`.
* `CountableSkeleton.iterate_chargedPhiAtShares_concave_charge` —
  `a Φ_γ^n(0) + b Φ_{γ′}^n(0) ≤ Φ_{aγ + bγ′}^n(0)` for every `n`.
* `CountableSkeleton.chargedLfp_concave_charge` —
  `a Γ̄_γ + b Γ̄_{γ′} ≤ Γ̄_{aγ + bγ′}`; no floor, no positive rule floor, no productivity.
* `CountableSkeleton.concaveOn_chargedPhiAtShares_joint`,
  `CountableSkeleton.concaveOn_iterate_chargedPhiAtShares_zero`,
  `CountableSkeleton.concaveOn_chargedLfp` — the same three as `ConcaveOn ℝ≥0` on the
  whole space.
* `CountableSkeleton.prodCharge_smul_add_smul` — the joint linearity of `γ_x(p)`.

## Modeling decisions

* **Charges and scalars.** A charge is `∀ R, G.Production R → ℝ≥0`, so a combination of charges
  has coefficients in `ℝ≥0`; vectors live in `[0, ∞]^V` and are scaled through the coercion
  `ℝ≥0 → ℝ≥0∞`. The `ConcaveOn` forms use `ℝ≥0` as the scalars on both sides.
* **Concave without normalisation.** The explicit forms hold for all `a, b ≥ 0`, not only
  `a + b = 1`: each map `f` is superadditive and satisfies `a f(z) ≤ f(a z)` for `a ≥ 0`. The
  `ConcaveOn` forms are their restriction to `a + b = 1`.
* **The least fixed point at every charge.** `Γ̄_γ = CountableSkeleton.chargedLfp γ m` is
  the least fixed point in `[0, ∞]^V`; the inequality holds there whether it is finite, infinite
  or zero at a rule. Where it is finite and positive it is the solved charge of the shares.
* **Shares.** The hypothesis on the shares is positivity and finiteness of every share, which
  every share profile has; it is the hypothesis of the harmonic-mean concavity
  (`ENNReal.mul_weightedHarmonicMean_add_mul_le`).

## Scope

* Only concavity is stated: the Euler identity of degree-one homogeneity, differentiability in
  the charge and monotonicity in the charge are not stated here.
* Concavity is of the least fixed point; at a charge where the charged operator has other fixed
  points finite and positive, nothing is said about them.
* Shares with a zero or infinite entry are not covered.

## Tags

countable skeleton, charged operator, least fixed point, solved charge, concavity, charge,
weighted harmonic mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The production charge is linear in the charge and the vector jointly:
`(aγ + bγ′)_{ax + by}(p) = a γ_x(p) + b γ′_y(p)`. -/
theorem prodCharge_smul_add_smul (γ γ' : ∀ R, G.Production R → ℝ≥0) (a b : ℝ≥0)
    (x y : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    G.prodCharge (a • γ + b • γ') ((a : ℝ≥0∞) • x + (b : ℝ≥0∞) • y) p =
      a * G.prodCharge γ x p + b * G.prodCharge γ' y p := by
  simp only [prodCharge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.coe_add,
    ENNReal.coe_mul, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  simp only [mul_left_comm (a : ℝ≥0∞), mul_left_comm (b : ℝ≥0∞)]
  ring

/-- **Joint concavity of the charged operator in the charge and the vector**, at unnormalised shares
and every `a, b ≥ 0`: `a Φ_γ(x) + b Φ_{γ′}(y) ≤ Φ_{aγ + bγ′}(a x + b y)`, at every pair of points
of `[0, ∞]^V`. -/
theorem chargedPhiAtShares_concave_joint {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (γ γ' : ∀ R, G.Production R → ℝ≥0) (a b : ℝ≥0)
    (x y : V → ℝ≥0∞) :
    (a : ℝ≥0∞) • G.chargedPhiAtShares γ m x + (b : ℝ≥0∞) • G.chargedPhiAtShares γ' m y ≤
      G.chargedPhiAtShares (a • γ + b • γ') m ((a : ℝ≥0∞) • x + (b : ℝ≥0∞) • y) := by
  intro R
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    chargedPhiAtShares_apply_eq_weightedHarmonicMean]
  have h : (fun p : G.Production R =>
        G.prodCharge (a • γ + b • γ') ((a : ℝ≥0∞) • x + (b : ℝ≥0∞) • y) p) =
      (a : ℝ≥0∞) • (fun p : G.Production R => G.prodCharge γ x p) +
        (b : ℝ≥0∞) • fun p : G.Production R => G.prodCharge γ' y p := by
    funext p
    simp only [prodCharge_smul_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact ENNReal.mul_weightedHarmonicMean_add_mul_le (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2) (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2) _ _

/-- **Every iterate of the charged operator from `0` is concave in the charge**, at unnormalised
shares and every `a, b ≥ 0`: `a Φ_γ^n(0) + b Φ_{γ′}^n(0) ≤ Φ_{aγ + bγ′}^n(0)`. -/
theorem iterate_chargedPhiAtShares_concave_charge {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (γ γ' : ∀ R, G.Production R → ℝ≥0) (a b : ℝ≥0) (n : ℕ) :
    (a : ℝ≥0∞) • (G.chargedPhiAtShares γ m)^[n] 0 +
        (b : ℝ≥0∞) • (G.chargedPhiAtShares γ' m)^[n] 0 ≤
      (G.chargedPhiAtShares (a • γ + b • γ') m)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (chargedPhiAtShares_concave_joint hm γ γ' a b _ _).trans
      ((G.chargedPhiAtShares (a • γ + b • γ') m).monotone ih)

/-- **The least fixed point is concave in the charge**, at unnormalised shares and every
`a, b ≥ 0`: `a Γ̄_γ + b Γ̄_{γ′} ≤ Γ̄_{aγ + bγ′}`, with no floor and no positive rule floor. -/
theorem chargedLfp_concave_charge {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (γ γ' : ∀ R, G.Production R → ℝ≥0) (a b : ℝ≥0) :
    (a : ℝ≥0∞) • G.chargedLfp γ m + (b : ℝ≥0∞) • G.chargedLfp γ' m ≤
      G.chargedLfp (a • γ + b • γ') m := by
  set z := G.chargedLfp (a • γ + b • γ') m
  have hfix : G.chargedPhiAtShares (a • γ + b • γ') m z = z :=
    chargedPhiAtShares_chargedLfp _ _
  have hb : (b : ℝ≥0∞) • G.chargedLfp γ' m ≤ z := by
    refine OrderHom.lfp_induction (p := fun y => (b : ℝ≥0∞) • y ≤ z) _ (fun y hy _ => ?_)
      (fun s hs => ?_)
    · have h := chargedPhiAtShares_concave_joint hm γ γ' a b 0 y
      rw [smul_zero, zero_add] at h
      calc (b : ℝ≥0∞) • G.chargedPhiAtShares γ' m y
          ≤ (a : ℝ≥0∞) • G.chargedPhiAtShares γ m 0 + (b : ℝ≥0∞) • G.chargedPhiAtShares γ' m y :=
            le_add_self
        _ ≤ G.chargedPhiAtShares (a • γ + b • γ') m ((b : ℝ≥0∞) • y) := h
        _ ≤ G.chargedPhiAtShares (a • γ + b • γ') m z :=
            (G.chargedPhiAtShares (a • γ + b • γ') m).monotone hy
        _ = z := hfix
    · intro R
      simp only [Pi.smul_apply, smul_eq_mul, sSup_apply, ENNReal.mul_iSup]
      exact iSup_le fun y => hs y y.2 R
  refine OrderHom.lfp_induction
    (p := fun x => (a : ℝ≥0∞) • x + (b : ℝ≥0∞) • G.chargedLfp γ' m ≤ z) _
    (fun x hx _ => ?_) (fun s hs => ?_)
  · have h := chargedPhiAtShares_concave_joint hm γ γ' a b x (G.chargedLfp γ' m)
    rw [chargedPhiAtShares_chargedLfp] at h
    exact h.trans (((G.chargedPhiAtShares (a • γ + b • γ') m).monotone hx).trans hfix.le)
  · intro R
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sSup_apply, ENNReal.mul_iSup]
    rcases isEmpty_or_nonempty s with hs0 | hs0
    · simpa using hb R
    · rw [ENNReal.iSup_add]
      exact iSup_le fun x => hs x x.2 R

/-! ### Concavity over the scalars `ℝ≥0` -/

/-- **The charged operator is jointly concave** in the charge and the vector, over the scalars `ℝ≥0`
on the whole space of charges and vectors of `[0, ∞]^V`, at unnormalised shares. -/
theorem concaveOn_chargedPhiAtShares_joint {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) :
    ConcaveOn ℝ≥0 Set.univ
      fun z : (∀ R, G.Production R → ℝ≥0) × (V → ℝ≥0∞) => G.chargedPhiAtShares z.1 m z.2 :=
  ⟨convex_univ, fun z _ z' _ a b _ _ _ => by
    simpa only [ENNReal.smul_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
      chargedPhiAtShares_concave_joint hm z.1 z'.1 a b z.2 z'.2⟩

/-- **Every iterate of the charged operator from `0` is concave in the charge**, over the scalars
`ℝ≥0` on the whole space of charges, at unnormalised shares. -/
theorem concaveOn_iterate_chargedPhiAtShares_zero {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (n : ℕ) :
    ConcaveOn ℝ≥0 Set.univ fun γ : ∀ R, G.Production R → ℝ≥0 =>
      (G.chargedPhiAtShares γ m)^[n] 0 :=
  ⟨convex_univ, fun γ _ γ' _ a b _ _ _ => by
    simpa only [ENNReal.smul_def] using iterate_chargedPhiAtShares_concave_charge hm γ γ' a b n⟩

/-- **The least fixed point is concave in the charge**, over the scalars `ℝ≥0` on the whole space
of charges, at unnormalised shares: `γ ↦ Γ̄_γ` is concave, with no floor and no positive rule
floor. -/
theorem concaveOn_chargedLfp {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) :
    ConcaveOn ℝ≥0 Set.univ fun γ : ∀ R, G.Production R → ℝ≥0 => G.chargedLfp γ m :=
  ⟨convex_univ, fun γ _ γ' _ a b _ _ _ => by
    simpa only [ENNReal.smul_def] using chargedLfp_concave_charge hm γ γ' a b⟩

end CountableSkeleton

end PricedGrammars
