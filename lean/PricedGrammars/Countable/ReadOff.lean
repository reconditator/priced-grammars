/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law

/-!
# The read-offs of a law, the excess, and the certified share sets

For a law `Q` and a vector `y`, the family of `Q` at `y` is `CountableSkeleton.lawFamily`
(`sp^y_p = Q(p|R)·γ_y(p)/y(R)`). Read at a finite positive solution `x = d^γ_Q + M_Q x` it is the
*read-off at `x`*; read at the law's own expected charge `Γ̄^γ_Q` it is the *exact read-off*; and
for a solved charge, the exact read-off of the law priced there is the *read-off of the priced
law* `rtr`. Where `y` and `Γ̄^γ_Q` are finite, the *excess* of `y` is the real vector
`y − Γ̄^γ_Q`, of either sign. At a vector `y`, the *certified share set* is the set of share
profiles whose charged operator lowers `y`; the *bounded-charge profiles* are those whose least
fixed point is bounded over the rules.

## Main definitions

* `CountableSkeleton.excess` — the excess `y − Γ̄^γ_Q`, a real vector.
* `CountableSkeleton.chartInv` — the exact read-off `sp^{Γ̄^γ_Q}` of a law.
* `CountableSkeleton.IsSolvedCharge.readOffPricedLaw` — the exact read-off of the law priced at a
  solved charge.
* `CountableSkeleton.readOffPricedLaw` — `rtr(sp)`, the read-off of the priced law as a total
  function of the shares, read at the least fixed point.
* `CountableSkeleton.certifiedShareSet` — the certified share set `𝔈_y`.
* `CountableSkeleton.boundedChargeProfiles` — the bounded-charge profiles `𝔗_γ`.

## Main results

* `CountableSkeleton.excess_nonneg_iff`, `CountableSkeleton.expectedCharge_add_ofReal_excess`
  — where `y` and `Γ̄^γ_Q` are finite at a rule: the excess is nonnegative there iff
  `Γ̄^γ_Q ≤ y`, and then `Γ̄^γ_Q + excess = y` there.
* `CountableSkeleton.isUnnormalizedShares_chartInv` — at a charge positive on every production,
  for a strictly positive law of finite expected charge, the exact read-off is unnormalised shares.
* `CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq` — where the least fixed point is a solved
  charge, the total read-off of the priced law agrees with the read-off at that solved charge.
* `CountableSkeleton.mem_certifiedShareSet_iff` — the series form of membership: a share profile
  with `Σ_p sp_p/γ_y(p) ≥ 1/y(R)` at every rule; no hypothesis.
* `CountableSkeleton.mem_boundedChargeProfiles_iff` — a profile is of bounded charge iff one
  finite constant bounds its least fixed point at every rule.

## Modeling decisions

* **The read-off at a solution is the family.** The read-off at `x` has the formula of the family
  of the law at `x`, so it is `CountableSkeleton.lawFamily γ Q x` read at a finite positive
  solution `x = d^γ_Q + M_Q x`, with no second definition.
* **The excess is real.** `excess` subtracts the real readings `ENNReal.toReal` of `y` and of
  `Γ̄^γ_Q`. JUNK VALUE: where `y(R)` or `Γ̄^γ_Q(R)` is `⊤`, its reading is `0`; every statement
  about the excess carries finiteness at the rules it reads.
* **Total read-offs.** `chartInv` is defined at every law; it is the exact read-off where `Γ̄^γ_Q`
  is finite and positive (finite expected charge, a positive charge). JUNK VALUE: where
  `Γ̄^γ_Q(R) = ⊤` its row at `R` is not a share row. The read-off of the priced law inherits this.
  `readOffPricedLaw γ m` is total in the shares so that it can be composed with itself; it reads the
  pricing output at the least fixed point, which is a law only where that point is a solved charge.
  JUNK VALUE: where the least fixed point is not a solved charge (zero or infinite at a rule) its
  rows are the formula read at a pricing output that is not a law; every statement about it carries
  the solved-charge hypothesis.
* **Sets of profiles.** `𝔈_y` and `𝔗_γ` are sets of share vectors whose members are share
  profiles; the boundedness and positivity of `y` that the certified share set assumes are carried
  by the statements that read it.

## Scope

That the read-off at a solution, or the exact read-off, sums to one at every rule, that its
pricing output is the law, and the share-scale formula along the family are not stated here. The
uniform metric and the product topology on profiles are not defined.

## Tags

countable skeleton, read-off, exact read-off, excess, certified share set, bounded-charge profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The excess** `y − Γ̄^γ_Q` of a vector `y` over the expected charge of a row function, as a
real vector of either sign, meaningful where `y` and `Γ̄^γ_Q` are finite at every rule.
JUNK VALUE: a coordinate that is `⊤` is read as `0`. -/
def excess (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (y : V → ℝ≥0∞) :
    V → ℝ :=
  fun R => (y R).toReal - (G.expectedCharge γ Q R).toReal

/-- **The exact read-off** `sp^{Γ̄^γ_Q}_p = Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` of a law: the family of `Q`
at its own expected charge. JUNK VALUE: where `Γ̄^γ_Q(R)` is `0` or `⊤` the row at `R` is zero. -/
def chartInv (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) : ∀ R, G.Production R → ℝ≥0∞ :=
  G.lawFamily γ Q (G.expectedCharge γ Q.rows)

/-- **The certified share set** `𝔈_y`: the share profiles `sp` whose charged operator lowers `y`,
`Φ_sp(y) ≤ y` at every rule (read at a bounded positive `y`). -/
def certifiedShareSet (γ : ∀ R, G.Production R → ℝ≥0) (y : V → ℝ≥0∞) :
    Set (∀ R, G.Production R → ℝ≥0∞) :=
  {m | G.IsShareProfile m ∧ G.chargedPhiAtShares γ m y ≤ y}

/-- **The bounded-charge profiles** `𝔗_γ`: the share profiles whose least fixed point is bounded
over the rules, `sup_R Γ̄_sp(R) < ∞`. -/
def boundedChargeProfiles (γ : ∀ R, G.Production R → ℝ≥0) : Set (∀ R, G.Production R → ℝ≥0∞) :=
  {m | G.IsShareProfile m ∧ ⨆ R, G.chargedLfp γ m R < ⊤}

variable {G}

/-- **The read-off of the priced law** at a solved charge `x`: the exact read-off of the law priced
at `x`. At a share profile `sp` and its least fixed point (when that is a solved charge) this is
`rtr(sp)`; it is unnormalised shares at a positive charge and unnormalised shares `m` where the
priced law is of finite expected charge
(`CountableSkeleton.IsSolvedCharge.isUnnormalizedShares_readOffPricedLaw`). -/
def IsSolvedCharge.readOffPricedLaw {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  G.chartInv γ h.pricedLaw

/-! ### The excess -/

theorem excess_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) (R : V) :
    G.excess γ Q y R = (y R).toReal - (G.expectedCharge γ Q R).toReal := rfl

/-- Where `y` and the expected charge are finite, the excess is nonnegative exactly where `y`
lies above the expected charge. -/
theorem excess_nonneg_iff {γ : ∀ R, G.Production R → ℝ≥0} {Q : ∀ R, G.Production R → ℝ≥0∞}
    {y : V → ℝ≥0∞} {R : V} (hy : y R ≠ ⊤) (hQ : G.expectedCharge γ Q R ≠ ⊤) :
    0 ≤ G.excess γ Q y R ↔ G.expectedCharge γ Q R ≤ y R := by
  rw [excess_apply, sub_nonneg, ENNReal.toReal_le_toReal hQ hy]

/-- Where `y` and the expected charge are finite and `Γ̄^γ_Q ≤ y`, the expected charge plus the
excess is `y`. -/
theorem expectedCharge_add_ofReal_excess {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} {R : V} (hy : y R ≠ ⊤)
    (hQ : G.expectedCharge γ Q R ≠ ⊤) (hle : G.expectedCharge γ Q R ≤ y R) :
    G.expectedCharge γ Q R + ENNReal.ofReal (G.excess γ Q y R) = y R := by
  rw [excess_apply, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy,
    ENNReal.ofReal_toReal hQ, add_tsub_cancel_of_le hle]

/-! ### The read-offs -/

theorem chartInv_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V)
    (p : G.Production R) :
    G.chartInv γ Q R p =
      Q.productionLaw R p * G.prodChargeAtExpected γ Q.rows R p /
        G.expectedCharge γ Q.rows R := rfl

/-- **The exact read-off is unnormalised shares** at a charge positive on every production, for a
strictly positive law of finite expected charge. -/
theorem isUnnormalizedShares_chartInv {γ : ∀ R, G.Production R → ℝ≥0} {Q : G.ProperLaw}
    (hγ : G.IsPositiveCharge γ) (hQ : IsPositiveLaw Q) (hfin : G.HasFiniteExpectedCharge γ Q.rows) :
    G.IsUnnormalizedShares (G.chartInv γ Q) :=
  isUnnormalizedShares_lawFamily hγ hQ (expectedCharge_pos hγ Q) hfin

variable (G) in
/-- **The read-off of the priced law** `rtr(sp)` as a total function of the shares `m`: the exact
read-off `P(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)` of the pricing output `P` at the least fixed point of the
charged operator. It is the read-off of a law where the least fixed point is a solved charge
(`IsSolvedCharge.readOffPricedLaw_eq`). JUNK VALUE: where the least fixed point is not a solved
charge, the rows are the formula read at a pricing output that is not a law. -/
def readOffPricedLaw (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => G.pricingOutput γ m (G.chargedLfp γ m) R p *
      G.prodChargeAtExpected γ (G.pricingOutput γ m (G.chargedLfp γ m)) R p /
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R

/-- **The two read-offs of the priced law agree** where the least fixed point is a solved
charge. -/
theorem IsSolvedCharge.readOffPricedLaw_eq {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsSolvedCharge γ m (G.chargedLfp γ m)) :
    h.readOffPricedLaw = G.readOffPricedLaw γ m := rfl

theorem IsSolvedCharge.readOffPricedLaw_apply {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) (R : V)
    (p : G.Production R) :
    h.readOffPricedLaw R p =
      G.pricingOutput γ m x R p *
          G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p /
        G.expectedCharge γ (G.pricingOutput γ m x) R := rfl

/-- **The read-off of the priced law is unnormalised shares** at a charge positive on every
production and unnormalised shares, where the priced law is of finite expected charge. Here the
priced law is the one at a solved charge `x` of `m`. -/
theorem IsSolvedCharge.isUnnormalizedShares_readOffPricedLaw {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hfin : G.HasFiniteExpectedCharge γ (G.pricingOutput γ m x)) :
    G.IsUnnormalizedShares h.readOffPricedLaw :=
  isUnnormalizedShares_chartInv hγ (h.isPositiveLaw_pricedLaw hm) hfin

/-! ### The certified share sets and the bounded-charge profiles -/

/-- **The series form of the certified share set**: `sp ∈ 𝔈_y` iff `sp` is a share profile with
`Σ_{p ∈ out(R)} sp_p/γ_y(p) ≥ 1/y(R)` at every rule. -/
theorem mem_certifiedShareSet_iff {γ : ∀ R, G.Production R → ℝ≥0}
    {y : V → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞} :
    m ∈ G.certifiedShareSet γ y ↔
      G.IsShareProfile m ∧ ∀ R, (y R)⁻¹ ≤ ∑' p, m R p / G.prodCharge γ y p := by
  refine and_congr_right fun _ => forall_congr' fun R => ?_
  rw [chargedPhiAtShares_apply, ENNReal.inv_le_iff_inv_le]

/-- **A profile is of bounded charge** iff one finite constant bounds its least fixed point at
every rule. -/
theorem mem_boundedChargeProfiles_iff {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} :
    m ∈ G.boundedChargeProfiles γ ↔
      G.IsShareProfile m ∧ ∃ C : ℝ≥0, ∀ R, G.chargedLfp γ m R ≤ C := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨C, hC⟩ => ?_⟩
  · exact ⟨(⨆ R, G.chargedLfp γ m R).toNNReal, fun R => by
      rw [ENNReal.coe_toNNReal h.ne]
      exact le_iSup (fun R => G.chargedLfp γ m R) R⟩
  · exact (iSup_le hC).trans_lt ENNReal.coe_lt_top

end CountableSkeleton

end PricedGrammars

end
