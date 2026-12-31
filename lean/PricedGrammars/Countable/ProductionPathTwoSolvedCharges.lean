/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Classical.NonnegKernel.PowerBounds
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SecantWalk

/-!
# On a productive skeleton under the rule floor one cheap infinite path gives two solved charges

On a countable skeleton, at a positive charge `γ` and unnormalised shares `m`, take a production
path `R₀ → R₁ → ⋯` (`IsProductionPath`: the production `p_n` of `R_n` references `R_{n+1}`,
`c_n ≥ 1` times; rules may repeat, and `p_n` may reference other rules). Read along the path

* the share product `B_n = ∏_{i<n} m(p_i)/c_i`;
* the pass resistance `ρ_n = (γ(p_n) + Σ_{S ≠ R_{n+1}} c_{p_n}(S)·b(S)) / (m(p_n)·B_n)`, the other
  references of `p_n` read at a vector `b`; its series is the path's accumulated charge over the
  share product;
* the side conductance `g_n = B_n·Σ_{q ≠ p_n} m(q)/γ(q)`, the other productions of `R_n` read at
  their own charges.

If both series are finite and `b` lies above the greatest fixed point, the least fixed point lies
strictly below the greatest at `R₀`: the solved charge is not unique there. The least and the
greatest fixed point are the solved charges this compares; on a productive skeleton under (RF)
both are, and the structural bound is a `b` in charges and shares alone.

The route is the secant walk of the pair (least, greatest) (`secantWalkKernel`): one minus their
ratio at `R₀` is the decreasing limit of the masses of the kernel's powers
(`iInf_tsum_secantWalkKernel_pow_chargedLfp`), and the walk follows the path forever with positive
probability. At each step it draws `p_n` with probability at least `1 − α_n`, where `α_n` is the
pricing output of the other productions, bounded by the least fixed point times the side conductance
over the share product; and it steps to `R_{n+1}` with probability at least `1 − β_n`, where `β_n`
is the share of `p_n`'s charge at the greatest fixed point off the path. A supersolution built from
the tail sums of the pass resistances bounds the least fixed point along the path; a subsolution
built from the tail sums of the side conductances bounds the greatest from below; together they make
`Σ α_n` and `Σ β_n` finite.

## Main definitions

* `CountableSkeleton.productionPathShareProduct`: `B_n`.
* `CountableSkeleton.productionPathOffCharge`: `γ(p_n) + Σ_{S ≠ R_{n+1}} c_{p_n}(S)·b(S)`.
* `CountableSkeleton.productionPathResistance`: `ρ_n`.
* `CountableSkeleton.productionPathSideConductance`: `g_n`.

## Main results

* `CountableSkeleton.chargedLfp_lt_gfp_of_isProductionPath`: positive charge, unnormalised shares,
  the least and the greatest fixed point solved charges, `b` above the greatest fixed point, both
  series finite: the least fixed point is strictly below the greatest at `R₀`.
* `CountableSkeleton.exists_isSolvedCharge_lt_of_isProductionPath`: the same on a productive
  skeleton under (RF), with `b` the structural bound: two solved charges differ at `R₀`.
* `CountableSkeleton.chargedLfp_le_productionPathShareProduct_mul_tsum`: at unnormalised shares,
  for any supersolution `w ≤ b`, `Γ̄(R_n) ≤ B_n·Σ_{j≥n} ρ_j` (in `[0, ∞]`, no series hypothesis).
* `CountableSkeleton.productionPathShareProduct_div_tsum_le_gfp`: at unnormalised shares,
  `B_n/Σ_{j≥n} g_j ≤ x^⊤(R_n)` (in `[0, ∞]`, no series hypothesis).

## Modeling decisions

* Values are in `[0, ∞]`; the two series hypotheses are `≠ ⊤`. A path is any sequence of rules
  with productions referencing the next rule; nothing asks the rules to be distinct, and the
  bounds along the path are built as an infimum (the supersolution) and a supremum (the
  subsolution) over the indices at which a rule recurs.
* The reference count `c_n` divides the share in `B_n`: the pass production's references to the
  next rule act as `c_n` parallel copies.
* The other references of the path's productions are read at a vector `b` above the greatest
  fixed point; `b` is the greatest fixed point itself in the sharpest form, the structural bound
  (`gfp_le_structuralBound`) in the form in charges and shares alone.
* The charge is positive on every production (`IsPositiveCharge`), as for the secant walk.

## Scope

* A sufficient condition only. It is not necessary: a chain whose pass production is written as
  two productions of half its share has the same pricing equation, two solved charges, and every
  production path of infinite pass resistance
  (`CountableSkeleton.ProductionPathNotNecessaryWitness.exists_isSolvedCharge_lt`,
  `CountableSkeleton.ProductionPathNotNecessaryWitness.tsum_productionPathResistance_eq_top`).
* Whether either series hypothesis can be dropped is not treated here.
* Nothing is claimed where the least or the greatest fixed point is not a solved charge; the form
  in charges and shares alone assumes a productive skeleton and (RF).
* The statement is at one rule `R₀`; uniqueness elsewhere is not addressed.
-/


@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Finset

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

section Definitions

variable (G : CountableSkeleton V)

/-- **The share product along a production path**: `B_n = ∏_{i<n} m(p_i)/c_{p_i}(R_{i+1})`, the
shares of the path's productions over their numbers of references to the path's next rule,
multiplied down to level `n`. -/
def productionPathShareProduct (m : ∀ R, G.Production R → ℝ≥0∞) (R : ℕ → V)
    (p : ∀ n, G.Production (R n)) (n : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ range n, m (R i) (p i) / G.mult (R i) (p i) (R (i + 1))

open Classical in
/-- **The charge of a path's production off the path** at a vector `b`: the production's own
charge plus its references other than the path's next rule, each read at `b`,
`γ(p_n) + Σ_{S ≠ R_{n+1}} c_{p_n}(S)·b(S)`. -/
def productionPathOffCharge (γ : ∀ R, G.Production R → ℝ≥0) (b : V → ℝ≥0∞) (R : ℕ → V)
    (p : ∀ n, G.Production (R n)) (n : ℕ) : ℝ≥0∞ :=
  γ (R n) (p n) + ∑ S ∈ (G.mult (R n) (p n)).support.erase (R (n + 1)),
    (G.mult (R n) (p n) S : ℝ≥0∞) * b S

/-- **The pass resistance of a production path at level `n`**, the other references read at `b`:
the charge off the path over the share and the share product,
`ρ_n = (γ(p_n) + Σ_{S ≠ R_{n+1}} c_{p_n}(S)·b(S)) / (m(p_n)·B_n)`. Its series is the path's
accumulated charge over the share product. -/
def productionPathResistance (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (b : V → ℝ≥0∞) (R : ℕ → V) (p : ∀ n, G.Production (R n)) (n : ℕ) : ℝ≥0∞ :=
  G.productionPathOffCharge γ b R p n / (m (R n) (p n) * G.productionPathShareProduct m R p n)

open Classical in
/-- **The side conductance of a production path at level `n`**: the share product times the
shares over the charges of the other productions of the path's rule,
`g_n = B_n·Σ_{q ≠ p_n} m(q)/γ(q)`. -/
def productionPathSideConductance (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : ℕ → V) (p : ∀ n, G.Production (R n)) (n : ℕ) :
    ℝ≥0∞ :=
  G.productionPathShareProduct m R p n *
    ∑' q, if q = p n then 0 else m (R n) q / (γ (R n) q : ℝ≥0∞)

end Definitions

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

open Classical in
/-- The production charge of a path's production splits into its references to the path's next
rule and its charge off the path. -/
theorem prodCharge_eq_mult_mul_add_productionPathOffCharge (x : V → ℝ≥0∞) {R : ℕ → V}
    {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) :
    G.prodCharge γ x (p n) =
      (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) * x (R (n + 1)) +
        G.productionPathOffCharge γ x R p n := by
  have hmem : R (n + 1) ∈ (G.mult (R n) (p n)).support := Finsupp.mem_support_iff.mpr (hp n)
  rw [prodCharge, productionPathOffCharge, ← Finset.add_sum_erase _ _ hmem]
  ring

/-- The share product grows by the next share over the next reference count. -/
theorem productionPathShareProduct_succ (R : ℕ → V) (p : ∀ n, G.Production (R n)) (n : ℕ) :
    G.productionPathShareProduct m R p (n + 1) =
      G.productionPathShareProduct m R p n * (m (R n) (p n) / G.mult (R n) (p n) (R (n + 1))) :=
  prod_range_succ _ _

/-- At unnormalised shares the share product is positive. -/
theorem productionPathShareProduct_ne_zero (hm : G.IsUnnormalizedShares m) {R : ℕ → V}
    (p : ∀ n, G.Production (R n)) (n : ℕ) : G.productionPathShareProduct m R p n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ =>
    (ENNReal.div_pos_iff.mpr ⟨(hm _ _).1.ne', ENNReal.natCast_ne_top _⟩).ne'

/-- Along a production path at unnormalised shares the share product is finite. -/
theorem productionPathShareProduct_ne_top (hm : G.IsUnnormalizedShares m) {R : ℕ → V}
    {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) :
    G.productionPathShareProduct m R p n ≠ ⊤ :=
  ENNReal.prod_ne_top fun i _ => ENNReal.div_ne_top (hm _ _).2 (by exact_mod_cast hp i)

/-- The reference count times the next share product is the share times the share product:
`c_{p_n}(R_{n+1})·B_{n+1} = m(p_n)·B_n`. Here `p` is a production path through the rules `R`. -/
theorem mult_mul_productionPathShareProduct_succ {R : ℕ → V} {p : ∀ n, G.Production (R n)}
    (hp : G.IsProductionPath R p) (n : ℕ) :
    (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) * G.productionPathShareProduct m R p (n + 1) =
      m (R n) (p n) * G.productionPathShareProduct m R p n := by
  have h0 : (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp n
  rw [productionPathShareProduct_succ, mul_left_comm,
    ENNReal.mul_div_cancel h0 (ENNReal.natCast_ne_top _), mul_comm]

open Classical in
/-- The charge off the path is monotone in the vector the other references are read at. -/
theorem productionPathOffCharge_mono {x y : V → ℝ≥0∞} (hxy : x ≤ y) (R : ℕ → V)
    (p : ∀ n, G.Production (R n)) (n : ℕ) :
    G.productionPathOffCharge γ x R p n ≤ G.productionPathOffCharge γ y R p n := by
  unfold productionPathOffCharge
  gcongr with S
  exact hxy S

/-- **The step of the backward tail sums**: with `Z_n = B_n·Σ_{j≥n} ρ_j`, the production charge of
the path's production, the next rule read at `Z_{n+1}` and the other references at `b`, over its
share is `Z_n`. Here `p` is a production path through the rules `R` and the shares are unnormalised.
-/
theorem productionPathOffCharge_add_div_eq (hm : G.IsUnnormalizedShares m) (b : V → ℝ≥0∞)
    {R : ℕ → V} {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) :
    ((G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) *
        (G.productionPathShareProduct m R p (n + 1) *
          ∑' j, G.productionPathResistance γ m b R p (n + 1 + j)) +
        G.productionPathOffCharge γ b R p n) / m (R n) (p n) =
      G.productionPathShareProduct m R p n *
        ∑' j, G.productionPathResistance γ m b R p (n + j) := by
  have hB0 := productionPathShareProduct_ne_zero hm p n
  have hBt := productionPathShareProduct_ne_top hm hp n
  have hm0 := (hm (R n) (p n)).1.ne'
  have hmt := (hm (R n) (p n)).2
  have hcan : ∀ a : ℝ≥0∞, m (R n) (p n) * a / m (R n) (p n) = a := fun a =>
    ((ENNReal.eq_div_iff hm0 hmt).mpr rfl).symm
  have hρ : G.productionPathShareProduct m R p n * G.productionPathResistance γ m b R p n =
      G.productionPathOffCharge γ b R p n / m (R n) (p n) := by
    rw [productionPathResistance, ← mul_div_assoc, mul_comm (m (R n) (p n)),
      ENNReal.mul_div_mul_left _ _ hB0 hBt]
  rw [← mul_assoc, mult_mul_productionPathShareProduct_succ hp, ENNReal.add_div, mul_assoc,
    hcan]
  have ht : ∑' j, G.productionPathResistance γ m b R p (n + j) =
      G.productionPathResistance γ m b R p n +
        ∑' j, G.productionPathResistance γ m b R p (n + 1 + j) := by
    rw [tsum_eq_zero_add' ENNReal.summable, add_zero]
    exact congrArg (G.productionPathResistance γ m b R p n + ·)
      (tsum_congr fun j => by rw [add_assoc, add_comm j 1])
  rw [ht, mul_add, hρ, add_comm]

/-- **A path of finite accumulated charge bounds the least fixed point**: at unnormalised shares,
for a supersolution `w` and a vector `b` above it, the least fixed point at the `n`-th rule of a
production path is at most the share product times the tail of the path's resistances,
`Γ̄(R_n) ≤ B_n·Σ_{j≥n} ρ_j`, the other references read at `b`. -/
theorem chargedLfp_le_productionPathShareProduct_mul_tsum (hm : G.IsUnnormalizedShares m)
    {w b : V → ℝ≥0∞} (hw : G.IsSupersolution γ m w) (hb : w ≤ b) {R : ℕ → V}
    {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) :
    G.chargedLfp γ m (R n) ≤
      G.productionPathShareProduct m R p n *
        ∑' j, G.productionPathResistance γ m b R p (n + j) := by
  set Z : ℕ → ℝ≥0∞ := fun n =>
    G.productionPathShareProduct m R p n * ∑' j, G.productionPathResistance γ m b R p (n + j)
  set y : V → ℝ≥0∞ := fun S => min (w S) (⨅ k, ⨅ (_ : R k = S), Z k)
  have hyZ : ∀ k, y (R k) ≤ Z k := fun k => (min_le_right _ _).trans
    ((iInf_le _ k).trans (iInf_le (fun _ : R k = R k => Z k) rfl))
  have hyb : y ≤ b := fun S => (min_le_left _ _).trans (hb S)
  have hsup : G.chargedPhiAtShares γ m y ≤ y := by
    intro S
    refine le_min (((G.chargedPhiAtShares γ m).mono fun T => min_le_left _ _) S |>.trans
      (hw S)) (le_iInf₂ fun k hk => ?_)
    subst hk
    refine (chargedPhiAtShares_apply_le_prodCharge_div (p := p k) γ y (hm _ _).1.ne'
      (hm _ _).2).trans ?_
    rw [prodCharge_eq_mult_mul_add_productionPathOffCharge y hp k]
    refine le_trans ?_ (productionPathOffCharge_add_div_eq (γ := γ) hm b hp k).le
    gcongr
    · exact hyZ (k + 1)
    · exact productionPathOffCharge_mono hyb R p k
  exact (OrderHom.lfp_le _ hsup (R n)).trans (hyZ n)

open Classical in
/-- **The step of the open tail sums**: with `T_n = Σ_{j≥n} g_j`, if `y` is at least
`B_{n+1}/T_{n+1}` at the path's next rule, the pricing sum of `y` at the path's `n`-th rule is at
most `T_n/B_n`. Here `p` is a production path through the rules `R` and the shares are unnormalised.
-/
theorem tsum_div_prodCharge_le_tsum_div (hm : G.IsUnnormalizedShares m) {R : ℕ → V}
    {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) {y : V → ℝ≥0∞}
    (hy : G.productionPathShareProduct m R p (n + 1) /
        ∑' j, G.productionPathSideConductance γ m R p (n + 1 + j) ≤ y (R (n + 1))) :
    ∑' q, m (R n) q / G.prodCharge γ y q ≤
      (∑' j, G.productionPathSideConductance γ m R p (n + j)) /
        G.productionPathShareProduct m R p n := by
  set B := G.productionPathShareProduct m R p n
  set T' := ∑' j, G.productionPathSideConductance γ m R p (n + 1 + j)
  set σ := ∑' q, if q = p n then 0 else m (R n) q / (γ (R n) q : ℝ≥0∞)
  have hB0 : B ≠ 0 := productionPathShareProduct_ne_zero hm p n
  have hBt : B ≠ ⊤ := productionPathShareProduct_ne_top hm hp n
  have hm0 := (hm (R n) (p n)).1.ne'
  have hmt := (hm (R n) (p n)).2
  have hT : ∑' j, G.productionPathSideConductance γ m R p (n + j) = B * σ + T' := by
    rw [tsum_eq_zero_add' ENNReal.summable, add_zero]
    exact congrArg (G.productionPathSideConductance γ m R p n + ·)
      (tsum_congr fun j => by rw [add_assoc, add_comm j 1])
  have hside : (∑' q, if q = p n then 0 else m (R n) q / G.prodCharge γ y q) ≤ σ := by
    refine ENNReal.tsum_le_tsum fun q => ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.div_le_div_left (le_self_add) _
  have hpass : m (R n) (p n) / G.prodCharge γ y (p n) ≤ T' / B := by
    have hden : (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) *
        (G.productionPathShareProduct m R p (n + 1) / T') ≤ G.prodCharge γ y (p n) := by
      rw [prodCharge_eq_mult_mul_add_productionPathOffCharge y hp n]
      exact le_add_right (mul_le_mul_right hy _)
    refine (ENNReal.div_le_div_left hden _).trans_eq ?_
    have key : ∀ a b t : ℝ≥0∞, a ≠ 0 → a ≠ ⊤ → b ≠ 0 → b ≠ ⊤ → a / (a * b / t) = t / b := by
      intro a b t ha0 hat hb0 hbt
      rw [div_eq_mul_inv a, ENNReal.inv_div (Or.inr (ENNReal.mul_ne_top hat hbt))
        (Or.inr (mul_ne_zero ha0 hb0)), ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ ha0 hat]
    rw [← mul_div_assoc, mult_mul_productionPathShareProduct_succ hp]
    exact key _ _ _ hm0 hmt hB0 hBt
  rw [ENNReal.tsum_eq_add_tsum_ite (p n), hT, ENNReal.add_div, add_comm (B * σ / B)]
  have hcan : B * σ / B = σ := ((ENNReal.eq_div_iff hB0 hBt).mpr rfl).symm
  rw [hcan]
  exact add_le_add hpass hside

/-- **A path of finite side conductance bounds the greatest fixed point from below**: at
unnormalised shares, at the `n`-th rule of a production path the greatest fixed point is at least
the share product over the tail of the side conductances, `B_n/Σ_{j≥n} g_j ≤ x^⊤(R_n)`. -/
theorem productionPathShareProduct_div_tsum_le_gfp (hm : G.IsUnnormalizedShares m)
    {R : ℕ → V} {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) (n : ℕ) :
    G.productionPathShareProduct m R p n /
        ∑' j, G.productionPathSideConductance γ m R p (n + j) ≤
      (G.chargedPhiAtShares γ m).gfp (R n) := by
  set L : ℕ → ℝ≥0∞ := fun n =>
    G.productionPathShareProduct m R p n / ∑' j, G.productionPathSideConductance γ m R p (n + j)
  set y : V → ℝ≥0∞ := fun S => ⨆ k, ⨆ (_ : R k = S), L k
  have hLy : ∀ k, L k ≤ y (R k) := fun k =>
    (le_iSup (fun _ : R k = R k => L k) rfl).trans (le_iSup (fun k' => ⨆ (_ : R k' = R k), L k') k)
  have hsub : y ≤ G.chargedPhiAtShares γ m y := by
    intro S
    refine iSup₂_le fun k hk => ?_
    subst hk
    rw [chargedPhiAtShares_apply, ENNReal.le_inv_iff_le_inv,
      ENNReal.inv_div (Or.inr (productionPathShareProduct_ne_top hm hp k))
        (Or.inr (productionPathShareProduct_ne_zero hm p k))]
    exact tsum_div_prodCharge_le_tsum_div hm hp k (hLy (k + 1))
  exact (hLy n).trans (OrderHom.le_gfp _ hsub (R n))

open Classical in
/-- At a solved charge the pricing output of one production and the mass the solved charge gives
the other productions of its rule add to one. -/
theorem pricingOutput_add_mul_tsum_ite_eq_one {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    {S : V} (q₀ : G.Production S) :
    G.pricingOutput γ m x S q₀ +
        x S * ∑' q, (if q = q₀ then 0 else m S q / G.prodCharge γ x q) = 1 := by
  have hfix : (∑' q, m S q / G.prodCharge γ x q)⁻¹ = x S := by
    rw [← chargedPhiAtShares_apply]; exact congrFun hx.fixed S
  have h0 : ∑' q, m S q / G.prodCharge γ x q ≠ 0 := by
    rw [← ENNReal.inv_ne_top, hfix]; exact hx.ne_top S
  have ht : ∑' q, m S q / G.prodCharge γ x q ≠ ⊤ := by
    rw [← ENNReal.inv_ne_zero, hfix]; exact (hx.pos S).ne'
  have h1 : x S * ∑' q, m S q / G.prodCharge γ x q = 1 := by
    rw [← hfix]; exact ENNReal.inv_mul_cancel h0 ht
  rw [ENNReal.tsum_eq_add_tsum_ite q₀, mul_add, ← mul_div_assoc, mul_comm (x S)] at h1
  exact h1

/-- At a vector finite at every rule and a positive charge, the share of the production charge of a
path's production carried by the path's next rule and the share carried off the path add to one. -/
theorem mult_mul_div_add_productionPathOffCharge_div_eq_one (hγ : G.IsPositiveCharge γ)
    {x : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤) {R : ℕ → V} {p : ∀ n, G.Production (R n)}
    (hp : G.IsProductionPath R p) (n : ℕ) :
    (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) * x (R (n + 1)) / G.prodCharge γ x (p n) +
        G.productionPathOffCharge γ x R p n / G.prodCharge γ x (p n) = 1 := by
  rw [← ENNReal.add_div, ← prodCharge_eq_mult_mul_add_productionPathOffCharge x hp n]
  exact ENNReal.div_self (prodCharge_pos x (hγ _ _)).ne' (prodCharge_ne_top γ hx _)

open Classical in
/-- **One cheap infinite path gives two solved charges**: at a positive charge and unnormalised
shares, with the least and the greatest fixed point solved charges, if a production path from
`R₀` has a finite series of pass resistances, its other references read at some `b` above the
greatest fixed point, and a finite series of side conductances, then the least fixed point lies
strictly below the greatest at `R₀`. The route: the secant walk of the pair follows the path
forever with positive probability. -/
theorem chargedLfp_lt_gfp_of_isProductionPath (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hΓ' : G.IsSolvedCharge γ m (G.chargedPhiAtShares γ m).gfp) {R : ℕ → V}
    {p : ∀ n, G.Production (R n)} (hp : G.IsProductionPath R p) {b : V → ℝ≥0∞}
    (hb : (G.chargedPhiAtShares γ m).gfp ≤ b)
    (hρ : ∑' n, G.productionPathResistance γ m b R p n ≠ ⊤)
    (hg : ∑' n, G.productionPathSideConductance γ m R p n ≠ ⊤) :
    G.chargedLfp γ m (R 0) < (G.chargedPhiAtShares γ m).gfp (R 0) := by
  set x := G.chargedLfp γ m
  set x' := (G.chargedPhiAtShares γ m).gfp
  set A := ∑' n, G.productionPathResistance γ m b R p n
  set Gs := ∑' n, G.productionPathSideConductance γ m R p n
  set α : ℕ → ℝ≥0∞ := fun n =>
    x (R n) * ∑' q, (if q = p n then 0 else m (R n) q / G.prodCharge γ x q)
  set β : ℕ → ℝ≥0∞ := fun n => G.productionPathOffCharge γ x' R p n / G.prodCharge γ x' (p n)
  have hα1 := fun n => pricingOutput_add_mul_tsum_ite_eq_one hΓ (p n)
  have hβ1 := fun n => mult_mul_div_add_productionPathOffCharge_div_eq_one hγ hΓ'.ne_top hp n
  -- the kernel's entry along the path
  have hK : ∀ n, (1 - α n) * (1 - β n) ≤ G.secantWalkKernel γ m x x' (R n) (R (n + 1)) := by
    intro n
    rw [secantWalkKernel_eq_tsum x x' (hΓ'.pos _).ne' (hΓ'.ne_top _)]
    refine le_trans ?_ (ENNReal.le_tsum (p n))
    exact mul_le_mul' (tsub_le_iff_right.mpr (hα1 n).ge) (tsub_le_iff_right.mpr (hβ1 n).ge)
  -- each defect is below one
  have key : ∀ a c : ℝ≥0∞, a + c = 1 → a ≠ 0 → c < 1 := fun a c h ha => by
    have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
    calc c < c + a := ENNReal.lt_add_right hc ha
      _ = 1 := by rw [add_comm, h]
  have hαlt : ∀ n, α n < 1 := by
    intro n
    have hf : G.pricingOutput γ m x (R n) (p n) ≠ 0 := by
      rw [pricingOutput_apply]
      exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero (hm _ _).1.ne' (hΓ.pos _).ne',
        prodCharge_ne_top γ hΓ.ne_top _⟩
    exact key _ _ (hα1 n) hf
  have hβlt : ∀ n, β n < 1 := by
    intro n
    have he : (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) * x' (R (n + 1)) /
        G.prodCharge γ x' (p n) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨mul_ne_zero (by exact_mod_cast hp n) (hΓ'.pos _).ne',
        prodCharge_ne_top γ hΓ'.ne_top _⟩
    exact key _ _ (hβ1 n) he
  -- the defects add to a finite sum
  have hαs : ∑' n, α n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hρ hg) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hσ : (∑' q, (if q = p n then 0 else m (R n) q / G.prodCharge γ x q)) ≤
        ∑' q, (if q = p n then 0 else m (R n) q / (γ (R n) q : ℝ≥0∞)) := by
      refine ENNReal.tsum_le_tsum fun q => ?_
      split_ifs
      · exact le_rfl
      · exact ENNReal.div_le_div_left le_self_add _
    have hx := chargedLfp_le_productionPathShareProduct_mul_tsum hm
      (OrderHom.map_gfp (G.chargedPhiAtShares γ m)).le hb hp n
    have hZ : ∑' j, G.productionPathResistance γ m b R p (n + j) ≤ A :=
      ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective n) _
    calc α n ≤ (G.productionPathShareProduct m R p n *
          ∑' j, G.productionPathResistance γ m b R p (n + j)) *
          ∑' q, (if q = p n then 0 else m (R n) q / (γ (R n) q : ℝ≥0∞)) :=
          mul_le_mul' hx hσ
      _ = (∑' j, G.productionPathResistance γ m b R p (n + j)) *
          G.productionPathSideConductance γ m R p n := by
          rw [productionPathSideConductance]; ring
      _ ≤ A * G.productionPathSideConductance γ m R p n := mul_le_mul_left hZ _
  have hβs : ∑' n, β n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hρ hg) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun n => ?_
    set T' := ∑' j, G.productionPathSideConductance γ m R p (n + 1 + j)
    have hT' : T' ≤ Gs := ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective _) _
    have hlow := productionPathShareProduct_div_tsum_le_gfp (γ := γ) hm hp (n + 1)
    have hden : (G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) *
        (G.productionPathShareProduct m R p (n + 1) / T') ≤ G.prodCharge γ x' (p n) := by
      rw [prodCharge_eq_mult_mul_add_productionPathOffCharge x' hp n]
      exact le_add_right (mul_le_mul_right hlow _)
    have hd0 : m (R n) (p n) * G.productionPathShareProduct m R p n ≠ 0 :=
      mul_ne_zero (hm _ _).1.ne' (productionPathShareProduct_ne_zero hm p n)
    have hdt : m (R n) (p n) * G.productionPathShareProduct m R p n ≠ ⊤ :=
      ENNReal.mul_ne_top (hm _ _).2 (productionPathShareProduct_ne_top hm hp n)
    calc β n ≤ G.productionPathOffCharge γ b R p n /
          ((G.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) *
            (G.productionPathShareProduct m R p (n + 1) / T')) :=
          ENNReal.div_le_div (productionPathOffCharge_mono hb R p n) hden
      _ = G.productionPathResistance γ m b R p n * T' := by
          rw [← mul_div_assoc, mult_mul_productionPathShareProduct_succ hp, div_eq_mul_inv,
            ENNReal.inv_div (Or.inr hdt) (Or.inr hd0), productionPathResistance,
            ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      _ ≤ G.productionPathResistance γ m b R p n * Gs := mul_le_mul_right hT' _
  -- the secant walk follows the path forever with positive probability
  have hpos : 0 < (⨅ N, ∏ i ∈ range N, (1 - α i)) * ⨅ N, ∏ i ∈ range N, (1 - β i) :=
    ENNReal.mul_pos (ENNReal.iInf_prod_one_sub_pos hαlt hαs).ne'
      (ENNReal.iInf_prod_one_sub_pos hβlt hβs).ne'
  have hle : (⨅ N, ∏ i ∈ range N, (1 - α i)) * (⨅ N, ∏ i ∈ range N, (1 - β i)) ≤
      ⨅ N, ∑' S, (G.secantWalkKernel γ m x x' ^ N) (R 0) S := by
    refine le_iInf fun N => ?_
    calc (⨅ N, ∏ i ∈ range N, (1 - α i)) * (⨅ N, ∏ i ∈ range N, (1 - β i))
        ≤ (∏ i ∈ range N, (1 - α i)) * ∏ i ∈ range N, (1 - β i) :=
          mul_le_mul' (iInf_le _ N) (iInf_le _ N)
      _ = ∏ i ∈ range N, ((1 - α i) * (1 - β i)) := prod_mul_distrib.symm
      _ ≤ ∏ i ∈ range N, G.secantWalkKernel γ m x x' (R i) (R (i + 1)) :=
          prod_le_prod' fun i _ => hK i
      _ ≤ (G.secantWalkKernel γ m x x' ^ N) (R 0) (R N) :=
          NonnegKernel.prod_range_le_pow_apply _ R N
      _ ≤ ∑' S, (G.secantWalkKernel γ m x x' ^ N) (R 0) S := ENNReal.le_tsum _
  rw [iInf_tsum_secantWalkKernel_pow_chargedLfp hγ hm hΓ hΓ' (R 0)] at hle
  have hlt : x (R 0) / x' (R 0) < 1 := tsub_pos_iff_lt.mp (hpos.trans_le hle)
  rw [ENNReal.div_lt_iff (Or.inl (hΓ'.pos _).ne') (Or.inl (hΓ'.ne_top _)), one_mul] at hlt
  exact hlt

/-- **One cheap infinite path gives two solved charges, in charges and shares alone**: on a
productive skeleton, at a positive charge and unnormalised shares under the positive rule floor
(RF), if a production path from `R₀` has a finite series of pass resistances, its other references
read at the structural bound, and a finite series of side conductances, then two solved charges
differ at `R₀`. -/
theorem exists_isSolvedCharge_lt_of_isProductionPath (hP : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) {R : ℕ → V} {p : ∀ n, G.Production (R n)}
    (hp : G.IsProductionPath R p)
    (hρ : ∑' n, G.productionPathResistance γ m (G.structuralBound γ m) R p n ≠ ⊤)
    (hg : ∑' n, G.productionPathSideConductance γ m R p n ≠ ⊤) :
    ∃ x y, G.IsSolvedCharge γ m x ∧ G.IsSolvedCharge γ m y ∧ x (R 0) < y (R 0) :=
  ⟨_, _, isSolvedCharge_chargedLfp hP hm hRF, isSolvedCharge_gfp hP hm hRF,
    chargedLfp_lt_gfp_of_isProductionPath hγ hm (isSolvedCharge_chargedLfp hP hm hRF)
      (isSolvedCharge_gfp hP hm hRF) hp (gfp_le_structuralBound γ hm) hρ hg⟩

end CountableSkeleton

end PricedGrammars
