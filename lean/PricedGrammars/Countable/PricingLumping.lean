/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.Lumping
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.Order.FixedPointSemiconj
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart

/-!
# Pricing constant on the classes of a partition of the rules

Let `π : V → W` send each rule of a countable skeleton `G` to its class, `γ` be a charge and `m`
shares. The pricing `(γ, m)` is *lumpable* over `π` when the joint masses, under the shares at
`R`, of the pairs (charge of the production, class counts of its references) depend only on the
class of `R`: charge and shares are constant on the classes. A pricing `(γ', m')` on a skeleton `G'`
on the classes is *the lumping of `(γ, m)` along `π`* when those joint masses at `R` are the joint
masses of (charge, reference multiset) under `m'` at `π R`.

For a lumpable pricing the charged operator sends every class-constant vector to a class-constant
vector, so its least fixed point `Γ̄_m`, the lifted fixed point, is constant on the classes, and the
pricing output at any class-constant vector is lumpable. With finitely many classes, at unnormalised
shares, `Γ̄_m` is bounded on the productive rules, so at a share profile under a charge floor the
profile is exact, on a productive skeleton or not, and on a productive skeleton `Γ̄_m` is bounded.
Its pricing output is lumpable. Along a lumping onto `(γ', m')` the least fixed point is
`Γ̄_{m'} ∘ π`, the pricing outputs at class-constant vectors lump onto those of `(γ', m')`, the
harmonic parts agree, and for a surjective `π` so does exactness.

## Main definitions

* `CountableSkeleton.IsPricingLumpable γ m π` — charge and shares constant on the classes.
* `CountableSkeleton.IsPricingLumpingOf G G' π γ m γ' m'` — `(γ', m')` on `G'` is the lumping of
  `(γ, m)` along `π`.

## Main results

* `CountableSkeleton.prodCharge_comp` — the production charge at a
  class-constant vector is a function of its charge and class counts; no hypothesis.
* `CountableSkeleton.IsPricingLumpable.exists_chargedLfp_eq_comp` — for a lumpable pricing
  the least fixed point is a vector on the classes read through `π`.
* `CountableSkeleton.IsPricingLumpable.isLumpable_pricingOutput` — the pricing output at a
  class-constant vector is lumpable.
* `CountableSkeleton.IsPricingLumpable.iSup_chargedLfp_ne_top` — with finitely many classes, at
  unnormalised shares, `Γ̄_m` is bounded on the productive rules;
  `CountableSkeleton.IsPricingLumpable.isExactProfile` — at a share profile under a charge floor
  the profile is exact, no productive skeleton asked.
* `CountableSkeleton.IsPricingLumpable.mem_boundedChargeProfiles` — with finitely many classes, a
  productive skeleton, a share profile and a charge floor, `Γ̄_m` is bounded.
* `CountableSkeleton.IsPricingLumpable.isLumpable_pricingOutput_chargedLfp` — the pricing output
  at `Γ̄_m` is lumpable.
* `CountableSkeleton.IsPricingLumpingOf.isPricingLumpable`,
  `CountableSkeleton.IsPricingLumpingOf.chargedPhiAtShares_comp`,
  `CountableSkeleton.IsPricingLumpingOf.chargedLfp_eq_comp` (`Γ̄_m = Γ̄_{m'} ∘ π`),
  `CountableSkeleton.IsPricingLumpingOf.isLumpingOf_pricingOutput`,
  `CountableSkeleton.IsPricingLumpingOf.harmonicPart_comp`,
  `CountableSkeleton.IsPricingLumpingOf.isExactProfile_iff` (surjective `π`).

## Modeling decisions

* **Constant on the classes, through masses.** "Charge and profile constant on classes" is read
  on the joint masses of (charge, class counts) under the shares, the form in which the charged
  operator sees a row at a class-constant vector; it allows several productions with the same charge
  and class counts and rows of different sizes within a class.
* **Read, not formed.** The pricing output is computed from the charge and the shares; no row is
  edited.

## Scope

Finitely many classes are used only for boundedness and exactness. That a lumpable pricing
is exact is stated here under a charge floor; that a positive charge is enough is
`CountableSkeleton.IsPricingLumpable.isExactProfile_of_isPositiveCharge`. No statement is made about
fixed points of the charged operator other than the least one, nor about pricings that are not
constant on the classes.

## Tags

countable skeleton, pricing, charge, share profile, expected charge, lumpable, exact profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*}

open Classical in
/-- **Charge and shares constant on the classes**: at rules of one class, the joint masses under
the shares of (charge, class counts of the references) agree. -/
def IsPricingLumpable (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) : Prop :=
  ∀ R R', π R = π R' → ∀ x : ℝ≥0 × (W →₀ ℕ),
    ∑' p, (if (γ R p, (G.mult R p).mapDomain π) = x then m R p else 0) =
      ∑' p, (if (γ R' p, (G.mult R' p).mapDomain π) = x then m R' p else 0)

open Classical in
/-- **`(γ', m')` on `G'` is the lumping of the pricing `(γ, m)` along `π`**: the joint masses under
`m` at `R` of (charge, class counts of the references) are the joint masses under `m'` at `π R` of
(charge, reference multiset). -/
def IsPricingLumpingOf (G : CountableSkeleton V) (G' : CountableSkeleton W) (π : V → W)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (γ' : ∀ a, G'.Production a → ℝ≥0) (m' : ∀ a, G'.Production a → ℝ≥0∞) : Prop :=
  ∀ R (x : ℝ≥0 × (W →₀ ℕ)),
    ∑' p, (if (γ R p, (G.mult R p).mapDomain π) = x then m R p else 0) =
      ∑' p', (if (γ' (π R) p', G'.mult (π R) p') = x then m' (π R) p' else 0)

variable {G : CountableSkeleton V} {G' : CountableSkeleton W} {π : V → W}
  {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
  {γ' : ∀ a, G'.Production a → ℝ≥0} {m' : ∀ a, G'.Production a → ℝ≥0∞}

/-- **The production charge at a class-constant vector** is its charge plus
the class counts of its references paired with the vector on the classes. -/
theorem prodCharge_comp (γ : ∀ R, G.Production R → ℝ≥0) (π : V → W) (x : W → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (x ∘ π) p = γ R p + ∑' b, ((G.mult R p).mapDomain π b : ℝ≥0∞) * x b := by
  classical
  rw [prodCharge_eq_tsum]
  congr 1
  simp_rw [Finsupp.natCast_mapDomain_apply_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun S => ?_
  simp only [ite_mul, zero_mul, Function.comp_apply]
  exact (tsum_ite_eq (π S) fun b => (G.mult R p S : ℝ≥0∞) * x b).symm.trans
    (tsum_congr fun b => by simp only [eq_comm])

open Classical in
/-- The pricing seen through the masses of (charge, class counts): the share-weighted sum of any
function of the pair is the same at two rules. Here the pricing `(γ, m)` is lumpable over `π` and
the two rules have the same class. -/
theorem IsPricingLumpable.tsum_mul_eq_of_map_eq (h : G.IsPricingLumpable γ m π)
    (F : ℝ≥0 × (W →₀ ℕ) → ℝ≥0∞) {R R' : V} (hRR' : π R = π R') :
    ∑' p, m R p * F (γ R p, (G.mult R p).mapDomain π) =
      ∑' p, m R' p * F (γ R' p, (G.mult R' p).mapDomain π) := by
  rw [ENNReal.tsum_mul_comp_eq_tsum_fiber (m R) (fun p => (γ R p, (G.mult R p).mapDomain π)),
    ENNReal.tsum_mul_comp_eq_tsum_fiber (m R') (fun p => (γ R' p, (G.mult R' p).mapDomain π))]
  exact tsum_congr fun x => by rw [h R R' hRR' x]

open Classical in
/-- The pricing seen through the masses of (charge, class counts), along a lumping: the
share-weighted sum at `R` of any function of the pair is the sum at `π R` under the lumped pricing.
Here `(γ', m')` on `G'` is the lumping of `(γ, m)` along `π`. -/
theorem IsPricingLumpingOf.tsum_mul_eq (h : G.IsPricingLumpingOf G' π γ m γ' m')
    (F : ℝ≥0 × (W →₀ ℕ) → ℝ≥0∞) (R : V) :
    ∑' p, m R p * F (γ R p, (G.mult R p).mapDomain π) =
      ∑' p', m' (π R) p' * F (γ' (π R) p', G'.mult (π R) p') := by
  rw [ENNReal.tsum_mul_comp_eq_tsum_fiber (m R) (fun p => (γ R p, (G.mult R p).mapDomain π)),
    ENNReal.tsum_mul_comp_eq_tsum_fiber (m' (π R)) (fun p' => (γ' (π R) p', G'.mult (π R) p'))]
  exact tsum_congr fun x => by rw [h R x]

/-- **A pricing with a lumping is lumpable.** -/
theorem IsPricingLumpingOf.isPricingLumpable (h : G.IsPricingLumpingOf G' π γ m γ' m') :
    G.IsPricingLumpable γ m π :=
  fun R R' hRR' x => by rw [h R x, h R' x, hRR']

/-- The charged operator at a class-constant vector, as a mean over (charge, class counts). -/
theorem chargedPhiAtShares_comp_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) (x : W → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m (x ∘ π) R = (∑' p, m R p *
      (fun y : ℝ≥0 × (W →₀ ℕ) => ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * x b)⁻¹)
        (γ R p, (G.mult R p).mapDomain π))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  simp only [prodCharge_comp, div_eq_mul_inv]

/-- **The least fixed point of a lumpable pricing is constant on the classes**: it is a vector on
the classes read through `π`. -/
theorem IsPricingLumpable.exists_chargedLfp_eq_comp (h : G.IsPricingLumpable γ m π) :
    ∃ x' : W → ℝ≥0∞, G.chargedLfp γ m = x' ∘ π := by
  let g : (W → ℝ≥0∞) →o (W → ℝ≥0∞) :=
    ⟨fun s a => ⨆ (R) (_ : π R = a), G.chargedPhiAtShares γ m (s ∘ π) R, fun s t hst a =>
      iSup₂_mono fun R _ => (G.chargedPhiAtShares γ m).monotone (fun S => hst (π S)) R⟩
  have hR : ∀ s {R R' : V}, π R = π R' →
      G.chargedPhiAtShares γ m (s ∘ π) R = G.chargedPhiAtShares γ m (s ∘ π) R' :=
    fun s R R' hRR' => by
    rw [chargedPhiAtShares_comp_apply, chargedPhiAtShares_comp_apply]
    exact congrArg _ (h.tsum_mul_eq_of_map_eq (fun y : ℝ≥0 × (W →₀ ℕ) =>
      ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * s b)⁻¹) hRR')
  refine ⟨OrderHom.lfp g, OrderHom.lfp_eq_comp_of_semiconj π fun s => funext fun R => ?_⟩
  refine le_antisymm (le_iSup₂ (f := fun R' (_ : π R' = π R) =>
    G.chargedPhiAtShares γ m (s ∘ π) R') R rfl) (iSup₂_le fun R' hR' => (hR s hR').le)

open Classical in
/-- The class-count masses of the pricing output at a class-constant vector, as a mean over
(charge, class counts). -/
theorem tsum_ite_mapDomain_pricingOutput_comp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) (x : W → ℝ≥0∞) (R : V) (c : W →₀ ℕ) :
    ∑' p, (if (G.mult R p).mapDomain π = c then G.pricingOutput γ m (x ∘ π) R p else 0) =
      ∑' p, m R p * (fun y : ℝ≥0 × (W →₀ ℕ) => if y.2 = c then
        x (π R) / ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * x b) else 0)
        (γ R p, (G.mult R p).mapDomain π) := by
  refine tsum_congr fun p => ?_
  simp only [pricingOutput_apply, prodCharge_comp, Function.comp_apply]
  split_ifs <;> simp [mul_div_assoc]

open Classical in
/-- **The pricing output of a lumpable pricing at a class-constant vector is lumpable.** -/
theorem IsPricingLumpable.isLumpable_pricingOutput (h : G.IsPricingLumpable γ m π)
    (x : W → ℝ≥0∞) : G.IsLumpable (G.pricingOutput γ m (x ∘ π)) π := fun R R' hRR' c => by
  rw [tsum_ite_mapDomain_pricingOutput_comp, tsum_ite_mapDomain_pricingOutput_comp]
  simp only [← hRR']
  exact h.tsum_mul_eq_of_map_eq (fun y : ℝ≥0 × (W →₀ ℕ) => if y.2 = c then
    x (π R) / ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * x b) else 0) hRR'

/-- **Bounded**: with finitely many classes, a productive skeleton, a share profile and a charge
floor, the least fixed point of a lumpable pricing is bounded over the rules. -/
theorem IsPricingLumpable.mem_boundedChargeProfiles [Finite W] (h : G.IsPricingLumpable γ m π)
    (hG : G.Productive) (hm : G.IsShareProfile m) (hγ : G.HasChargeFloor γ) :
    m ∈ G.boundedChargeProfiles γ := by
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨x', hx'⟩ := h.exists_chargedLfp_eq_comp
  have hfin := (isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hγ).ne_top
  refine mem_boundedChargeProfiles_iff.mpr ⟨hm, ∑ b, (x' b).toNNReal, fun R => ?_⟩
  have hR : x' (π R) ≠ ⊤ := by simpa [hx'] using hfin R
  rw [hx', Function.comp_apply, ← ENNReal.coe_toNNReal hR, ENNReal.coe_le_coe]
  exact Finset.single_le_sum (f := fun b => (x' b).toNNReal) (fun _ _ => by positivity)
    (Finset.mem_univ _)

/-- **Bounded on the productive rules**: with finitely many classes, at unnormalised shares, the
least fixed point of a lumpable pricing is a vector on the classes, finite at every productive
rule, so it is bounded over the productive rules; the skeleton need not be productive. -/
theorem IsPricingLumpable.iSup_chargedLfp_ne_top [Finite W] (h : G.IsPricingLumpable γ m π)
    (hm : G.IsUnnormalizedShares m) :
    ⨆ R : {R : V // G.IsProductive R}, G.chargedLfp γ m R.1 ≠ ⊤ := by
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨x', hx⟩ := h.exists_chargedLfp_eq_comp
  refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := ∑ b, (x' b).toNNReal))
    (iSup_le fun R => ?_)
  have hR := chargedLfp_ne_top_of_isProductive γ hm R.2
  rw [hx, Function.comp_apply] at hR ⊢
  rw [← ENNReal.coe_toNNReal hR, ENNReal.coe_le_coe]
  exact Finset.single_le_sum (f := fun b => (x' b).toNNReal) (fun _ _ => by positivity)
    (Finset.mem_univ _)

/-- **Exact**: with finitely many classes, a share profile and a charge floor, a lumpable pricing
has an exact profile; the skeleton need not be productive. -/
theorem IsPricingLumpable.isExactProfile [Finite W] (h : G.IsPricingLumpable γ m π)
    (hm : G.IsShareProfile m) (hγ : G.HasChargeFloor γ) : G.IsExactProfile γ m :=
  isExactProfile_of_iSup_ne_top hm.1 hγ (fun R => (hm.2 R).le) (h.iSup_chargedLfp_ne_top hm.1)

/-- **The pricing output at the lifted fixed point is lumpable.** Here the pricing `(γ, m)` is
lumpable over `π`. -/
theorem IsPricingLumpable.isLumpable_pricingOutput_chargedLfp
    (h : G.IsPricingLumpable γ m π) :
    G.IsLumpable (G.pricingOutput γ m (G.chargedLfp γ m)) π := by
  obtain ⟨x', hx'⟩ := h.exists_chargedLfp_eq_comp
  rw [hx']
  exact h.isLumpable_pricingOutput x'

/-! ### Along a lumping onto a pricing on the classes -/

/-- **The charged operator lumps**: `Φ_m(x ∘ π) = Φ_{m'}(x) ∘ π`. Here `(γ', m')` on `G'` is the
lumping of `(γ, m)` along `π`. -/
theorem IsPricingLumpingOf.chargedPhiAtShares_comp (h : G.IsPricingLumpingOf G' π γ m γ' m')
    (x : W → ℝ≥0∞) :
    G.chargedPhiAtShares γ m (x ∘ π) = G'.chargedPhiAtShares γ' m' x ∘ π := by
  funext R
  have h' := chargedPhiAtShares_comp_apply (G := G') γ' m' id x (π R)
  simp only [Finsupp.mapDomain_id, Function.comp_id] at h'
  rw [Function.comp_apply, h', chargedPhiAtShares_comp_apply]
  exact congrArg _ (h.tsum_mul_eq (fun y : ℝ≥0 × (W →₀ ℕ) =>
    ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * x b)⁻¹) R)

/-- **The lifted fixed point**: the least fixed point of the charged operator is that of the lumping
read through `π`, `Γ̄_m = Γ̄_{m'} ∘ π`. Here `(γ', m')` on `G'` is the lumping of `(γ, m)` along
`π`. -/
theorem IsPricingLumpingOf.chargedLfp_eq_comp (h : G.IsPricingLumpingOf G' π γ m γ' m') :
    G.chargedLfp γ m = G'.chargedLfp γ' m' ∘ π :=
  OrderHom.lfp_eq_comp_of_semiconj π h.chargedPhiAtShares_comp

open Classical in
/-- **The pricing outputs lump**: at a class-constant vector the pricing output of `(γ, m)` lumps
onto the pricing output of `(γ', m')`. Here `(γ', m')` on `G'` is the lumping of `(γ, m)` along `π`.
-/
theorem IsPricingLumpingOf.isLumpingOf_pricingOutput (h : G.IsPricingLumpingOf G' π γ m γ' m')
    (x : W → ℝ≥0∞) :
    G.IsLumpingOf G' π (G.pricingOutput γ m (x ∘ π)) (G'.pricingOutput γ' m' x) := fun R c => by
  have h' := tsum_ite_mapDomain_pricingOutput_comp (G := G') γ' m' id x (π R) c
  simp only [Finsupp.mapDomain_id, Function.comp_id, id_eq] at h'
  rw [h', tsum_ite_mapDomain_pricingOutput_comp]
  exact h.tsum_mul_eq (fun y : ℝ≥0 × (W →₀ ℕ) => if y.2 = c then
    x (π R) / ((y.1 : ℝ≥0∞) + ∑' b, (y.2 b : ℝ≥0∞) * x b) else 0) R

/-- **The harmonic parts lump** at a class-constant vector. Here `(γ', m')` on `G'` is the lumping
of `(γ, m)` along `π`. -/
theorem IsPricingLumpingOf.harmonicPart_comp (h : G.IsPricingLumpingOf G' π γ m γ' m')
    (x : W → ℝ≥0∞) : G.harmonicPart γ m (x ∘ π) = G'.harmonicPart γ' m' x ∘ π :=
  (h.isLumpingOf_pricingOutput x).isLumpingOf_meanMatrix.harmonicPart_comp x

/-- **Exactness transfers both ways** along a lumping onto a pricing on the classes, for a
surjective partition map. -/
theorem IsPricingLumpingOf.isExactProfile_iff (h : G.IsPricingLumpingOf G' π γ m γ' m')
    (hπ : Function.Surjective π) : G.IsExactProfile γ m ↔ G'.IsExactProfile γ' m' := by
  rw [CountableSkeleton.isExactProfile_iff, CountableSkeleton.isExactProfile_iff,
    h.chargedLfp_eq_comp, h.harmonicPart_comp]
  refine ⟨fun h0 => funext fun b => ?_, fun h0 => by rw [h0]; rfl⟩
  obtain ⟨R, rfl⟩ := hπ b
  exact congrFun h0 R

end CountableSkeleton

end PricedGrammars
