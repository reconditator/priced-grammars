/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Classical.NonnegKernel.SubharmonicPart
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Countable.WidenedChart

/-!
# Comparing solved charges: lower bounds, harmonic parts, exact solved pairs

Four general facts on a countable skeleton, used to read witness grammars with infinitely many
rules.

* **A subsolution below a finite supersolution is below a solved charge.** If `z ≤ Φ_m(z)`, `z` is
  positive, `Φ_m(s) ≤ s`, `s` is finite and `z ≤ s`, the charged operator has a fixed point between
  `z` and `s`, finite and positive at every rule; under a charge floor at share scale at most one it
  is the least fixed point, so `z ≤ Γ̄_m`.
* **A subinvariant function below an excessive one lies below its harmonic part.** For a kernel `K`,
  if `g ≤ K g` and `g ≤ x` then `g ≤ lim_n K^n x`; read at a solved charge, a nonzero such `g` makes
  the profile inexact.
* **Exact solved charges are told apart by their laws.** At a closed profile, a solved charge `x`
  with harmonic part zero is the expected charge of its output, so the exact read-off of that output
  is the profile, two exact solved charges with one output are equal, and, where the least fixed
  point is a solved charge, an exact solved charge other than it carries a law that the profile does
  not price at its least fixed point.
* **Distinct harmonic functions give distinct profiles** pricing one law, under a charge floor, for
  a law of finite expected charge.

## Main results

* `CountableSkeleton.exists_isSolvedCharge_of_isSubsolution_le` — a solved charge between a
  positive subsolution and a finite supersolution above it (no floor).
* `CountableSkeleton.le_chargedLfp_of_isSubsolution` — the same under a charge floor at
  share scale at most one: the subsolution lies below the least fixed point.
* `CountableSkeleton.not_isExactAt_of_le_meanMatrix_smul` — a nonzero subinvariant
  function of the output's mean matrix below a solved charge makes it inexact.
* `CountableSkeleton.IsSolvedCharge.chartInv_pricedLaw_eq` — at a closed profile and a positive
  charge, the exact read-off of the law priced at an exact solved charge is the profile.
* `CountableSkeleton.IsSolvedCharge.le_of_pricingOutput_eq` — an exact solved charge lies below
  every solved charge (of any closed profile) with the same output.
* `CountableSkeleton.IsSolvedCharge.pricingOutput_ne_of_isExactAt` — two distinct exact solved
  charges of one closed profile price distinct laws.
* `CountableSkeleton.IsSolvedCharge.chart_ne_pricedLaw` — if the least fixed point is a solved
  charge and `x` is another, exact, solved charge, the profile's chart is not the law priced at `x`:
  at a positive charge, pricing after read-off of that law does not return it.
* `CountableSkeleton.lawFamily_expectedCharge_add_injOn` — under a charge floor, for a law of
  finite expected charge, distinct finite harmonic functions give distinct profiles.

## Modeling decisions

* Solved charges are `CountableSkeleton.IsSolvedCharge` (finite, positive, fixed); exactness at a
  point is `CountableSkeleton.IsExactAt` (harmonic part zero). Closed profiles (share scale one)
  are where a solved charge splits as the output's expected charge plus the harmonic part.

## Scope

* No floor is assumed except where stated; the lower bound by a subsolution identifies the least
  fixed point only through the uniqueness of the solved charge under a floor.

## Tags

countable skeleton, solved charge, subsolution, harmonic part, exact profile, chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y z s : V → ℝ≥0∞}

/-! ### Lower bounds by subsolutions -/

/-- **A solved charge between a subsolution and a supersolution**: if `z ≤ Φ_m(z)` is positive at
every rule, `Φ_m(s) ≤ s`, `s` is finite at every rule and `z ≤ s`, then some solved charge `x`
satisfies `z ≤ x ≤ s`. No floor. -/
theorem exists_isSolvedCharge_of_isSubsolution_le (hz : G.IsSubsolution γ m z)
    (hz0 : ∀ R, 0 < z R) (hs : G.IsSupersolution γ m s) (hzs : z ≤ s) (hsf : ∀ R, s R ≠ ⊤) :
    ∃ x, G.IsSolvedCharge γ m x ∧ z ≤ x ∧ x ≤ s := by
  set g : (V → ℝ≥0∞) →o (V → ℝ≥0∞) := OrderHom.const _ z ⊔ G.chargedPhiAtShares γ m
  have hgx : ∀ v, g v = z ⊔ G.chargedPhiAtShares γ m v := fun _ => rfl
  have hx := OrderHom.map_lfp g
  rw [hgx] at hx
  have hzx : z ≤ OrderHom.lfp g := le_sup_left.trans_eq hx
  have hxs : OrderHom.lfp g ≤ s := OrderHom.lfp_le g ((hgx s).trans_le (sup_le hzs hs))
  have hfix : G.chargedPhiAtShares γ m (OrderHom.lfp g) = OrderHom.lfp g := by
    refine le_antisymm (le_sup_right.trans_eq hx) ?_
    conv_lhs => rw [← hx]
    exact sup_le (hz.trans ((G.chargedPhiAtShares γ m).monotone hzx)) le_rfl
  exact ⟨OrderHom.lfp g, ⟨fun R => (hz0 R).trans_le (hzx R),
    fun R => ne_top_of_le_ne_top (hsf R) (hxs R), hfix⟩, hzx, hxs⟩

/-- **A subsolution lies below the least fixed point** under a charge floor at share scale at most
one, when it is positive and below a finite supersolution. -/
theorem le_chargedLfp_of_isSubsolution (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hz : G.IsSubsolution γ m z) (hz0 : ∀ R, 0 < z R)
    (hs : G.IsSupersolution γ m s) (hzs : z ≤ s) (hsf : ∀ R, s R ≠ ⊤) :
    z ≤ G.chargedLfp γ m := by
  obtain ⟨x, hx, hzx, -⟩ := exists_isSolvedCharge_of_isSubsolution_le hz hz0 hs hzs hsf
  rw [← eq_chargedLfp_of_hasChargeFloor hfl hms hx]
  exact hzx

/-! ### Inexactness from a subinvariant function -/

/-- **A nonzero subinvariant function below a vector makes it inexact**: if `g ≤ M_x g`, `g ≤ x`
and `g(R) ≠ 0` at some rule, the harmonic part at `x` is nonzero. -/
theorem not_isExactAt_of_le_meanMatrix_smul {g : V → ℝ≥0∞}
    (hgx : g ≤ x) (hg : g ≤ G.meanMatrix (G.pricingOutput γ m x) • g) {R : V} (hR : g R ≠ 0) :
    ¬ G.IsExactAt γ m x := by
  intro hex
  have h := NonnegKernel.le_harmonicPart_of_le_smul hgx hg R
  rw [← harmonicPart, hex] at h
  exact hR (le_antisymm h zero_le)

/-! ### Exact solved charges and their laws -/

/-- **The exact read-off of the law priced at an exact solved charge is the profile**, at a closed
profile and a charge positive on every production. -/
theorem IsSolvedCharge.chartInv_pricedLaw_eq (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (hex : G.IsExactAt γ m x) :
    G.chartInv γ hx.pricedLaw = m := by
  have he := (hx.isExactAt_iff_expectedCharge_eq hm).mp hex
  rw [chartInv, hx.pricedLaw_rows, he]
  exact hx.lawFamily_pricedLaw hγ

/-- **An exact solved charge is the least with its output**: if `x` is an exact solved charge of
the closed profile `m` and `y` a solved charge of the closed profile `m′` with the same pricing
output, then `x ≤ y`. -/
theorem IsSolvedCharge.le_of_pricingOutput_eq {m' : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hm' : G.IsClosedShareProfile m')
    (hx : G.IsSolvedCharge γ m x) (hex : G.IsExactAt γ m x) (hy : G.IsSolvedCharge γ m' y)
    (h : G.pricingOutput γ m x = G.pricingOutput γ m' y) : x ≤ y := by
  have he := (hx.isExactAt_iff_expectedCharge_eq hm).mp hex
  calc x = G.expectedCharge γ (G.pricingOutput γ m' y) := by rw [← h, he]
    _ ≤ G.expectedCharge γ (G.pricingOutput γ m' y) + G.harmonicPart γ m' y := le_self_add
    _ = y := hy.expectedCharge_add_harmonicPart hm'

/-- **Distinct exact solved charges price distinct laws** at one closed profile. -/
theorem IsSolvedCharge.pricingOutput_ne_of_isExactAt (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (hex : G.IsExactAt γ m x) (hy : G.IsSolvedCharge γ m y)
    (hey : G.IsExactAt γ m y) (hne : x ≠ y) : G.pricingOutput γ m x ≠ G.pricingOutput γ m y :=
  fun h => hne (le_antisymm (hx.le_of_pricingOutput_eq hm hm hex hy h)
    (hy.le_of_pricingOutput_eq hm hm hey hx h.symm))

/-- **Pricing after read-off misses the law at an exact solved charge other than the least fixed
point**: at a closed profile `m` whose least fixed point is a solved charge, if `x` is another
solved charge and exact, the chart of `m` is not the law priced at `x`; with a positive charge the
exact read-off of that law is `m` itself (`IsSolvedCharge.chartInv_pricedLaw_eq`). -/
theorem IsSolvedCharge.chart_ne_pricedLaw (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (hex : G.IsExactAt γ m x)
    (hl : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hne : x ≠ G.chargedLfp γ m) : G.chart γ m ≠ hx.pricedLaw.rows := by
  intro h
  refine hne (le_antisymm ?_ (chargedLfp_le_of_isSupersolution hx.fixed.le))
  exact hx.le_of_pricingOutput_eq hm hm hex hl h.symm

/-- **Distinct harmonic functions give distinct profiles pricing one law**: under a charge floor,
for a law of finite expected charge, `𝔥 ↦ sp^{Γ̄^γ_Q + 𝔥}` is injective on the finite
`M_Q`-harmonic functions. -/
theorem lawFamily_expectedCharge_add_injOn (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) :
    Set.InjOn (fun h => G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
      {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} := by
  intro h hh h' hh' heq
  rw [← harmonicPart_lawFamily_add hfl hQ hh.1 hh.2,
    ← harmonicPart_lawFamily_add hfl hQ hh'.1 hh'.2]
  simp only at heq
  rw [heq]

end CountableSkeleton

end PricedGrammars

end
