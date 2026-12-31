/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.LeaklessClass
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Solver.SolverJacobianPricingOutput

/-!
# The killed chain of the solver's tangent map, and when its radius tends to one

At a productive skeleton, a positive charge `γ` and a share vector `m`, the solver Jacobian `J`
conjugated by the solved charges `Γ̄` is a nonnegative matrix `J̃` with entries in `[0, 1]` and row
sums `1 - ℓ(R)`, where the root leak `ℓ(R) = Σ_p P(p|R)·γ(p)/Γ̄(p)` is positive. Its radius is
the radius of `J` and is at most one minus the least leak. For a nonnegative matrix with row sums
at most one, radius one holds exactly when some nonempty set of indices keeps the whole mass of
each of its rows inside itself; for a sequence of share vectors this gives the criteria for
`limsup ρ(J_n) = 1` and for `ρ(J_n) → 1` through the subsequential limits of `J̃_n`.

## Main definitions

* `Skeleton.killedChain` — `J̃ = D⁻¹ J D`, `D = diag Γ̄`.
* `Skeleton.rootLeak` — `ℓ(R) = Σ_p P(p|R)·γ(p)/Γ̄(p)`.

## Main results

* `Skeleton.killedChain_apply`, `Skeleton.killedChain_nonneg`, `Skeleton.killedChain_le_one`,
  `Skeleton.sum_killedChain`, `Skeleton.rootLeak_pos` — the entry formula, entries in `[0, 1]`,
  row sums `1 - ℓ(R)`, `ℓ(R) > 0`, on a productive skeleton at a positive charge and a share
  vector.
* `Skeleton.realRadius_solverJacobian_eq`, `Skeleton.realRadius_solverJacobian_le_one_sub`,
  `Skeleton.exists_min_rootLeak_realRadius_le` — `ρ(J) = ρ(J̃)` and `ρ(J) ≤ 1 - min_R ℓ(R) < 1`
  (nonempty rule set for the last two).
* `Skeleton.limsup_realRadius_solverJacobian_eq_one_iff` and
  `Skeleton.frequently_lt_realRadius_solverJacobian_iff` — along any sequence of share vectors,
  `limsup ρ(J_n) = 1`, and the radii `ρ(J_n)` exceed every `1 − ε` infinitely often, iff some
  subsequential limit of `J̃_n` has a closed class without leak.
* `Skeleton.tendsto_realRadius_solverJacobian_one_iff` — `ρ(J_n) → 1` iff every subsequential
  limit of `J̃_n` has one.
* `Skeleton.killedChain_limit_production_form` — when the chart, the descent fractions
  `c_p(S)Γ̄(S)/Γ̄(p)` and the root fractions `γ(p)/Γ̄(p)` converge along a subsequence, `J̃_n`
  converges to the mixture of the limit descent fractions, and a set keeps the mass of its rows
  iff every production of positive limit probability at a row of it has root fraction `0` and
  descent mass `1` into the set.

## Modeling decisions

* The radius is `Matrix.realRadius`; a class is a nonempty `Finset` of rules; the topology on
  matrices is the product topology; share vectors are the strictly positive ones of the library.
* The leak and the killed chain are written through the chart `P(p|R)` and the production
  charges `Γ̄(p) = γ(p) + Σ_S c_p(S)Γ̄(S)` of the library.
* The matrix theory (`Matrix.HasLeaklessClass`, radius one, subsequential limits) is in
  `PricedGrammars.Classical.NonnegMatrix.LeaklessClass`.
* The two criteria are stated through subsequences `φ` and their limits `A'`; a subsequential
  limit is automatically nonnegative with row sums at most one (`Matrix.substochastic_of_tendsto`).

## Scope

* Limits are taken of `J̃`, whose entries lie in `[0, 1]`, not of `J`; no statement about the
  entries of `J` along a sequence is made here.
* The criteria are about a sequence of share vectors at one charge `γ`; no approach to a wall
  point is singled out, and the pairing of a class with a divergent block of the grammar is not
  treated here.
* The finite skeleton only; the empty rule set is excluded where a radius is compared with `1`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The killed chain** of the solver Jacobian: `J̃ = D⁻¹ J D`, `D = diag Γ̄`, the solver Jacobian
`J` at a charge `γ` and a share vector `m`, conjugated by the solved charges `Γ̄ = chargedLfp γ m`.
On a productive skeleton, at a positive charge and a share vector, it has the radius of `J`
(`Skeleton.realRadius_solverJacobian_eq`). JUNK VALUE: a row with `Γ̄(R) = 0` is `0`. -/
noncomputable def killedChain (γ m : G.ProdFun) : Matrix V V ℝ :=
  (G.solverJacobian γ m).diagConj (G.chargedLfp γ m)

/-- **The root leak** `ℓ(R) = Σ_p P(p|R)·γ(p)/Γ̄(p)` of a rule: the probability-weighted share of
the rule's solved charge that is paid at the root, at the pricing output of a charge `γ` and a
share vector `m`. JUNK VALUE: a production with `Γ̄(p) = 0` enters as `0`. -/
noncomputable def rootLeak (γ m : G.ProdFun) (R : V) : ℝ :=
  ∑ p : G.Production R,
    G.chart γ m R p * γ R p / G.prodChargeFun γ (G.chargedLfp γ m) R p

variable {G} {γ m : G.ProdFun}

/-- The solved charges are positive on a productive skeleton at a positive charge and a share
vector. -/
theorem chargedLfp_pos_of_isShareVector (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) : 0 < G.chargedLfp γ m R :=
  (G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)).solvedCharge_pos R

/-- The solved charges through the productions are positive. Here `G` is productive, `γ` a positive
charge and `m` a share vector. -/
theorem prodChargeFun_chargedLfp_pos (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    0 < G.prodChargeFun γ (G.chargedLfp γ m) R p :=
  G.prodChargeFun_pos_of_nonneg hγ (fun S => (chargedLfp_pos_of_isShareVector hG hγ hm S).le) R p

/-- The chart's rows sum to one. Here `G` is productive, `γ` a positive charge and `m` a share
vector. -/
theorem sum_chart_eq_one (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) : ∑ p : G.Production R, G.chart γ m R p = 1 := by
  have hacc := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)
  have hharm := hacc.harmonic R
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓ := hacc.solvedCharge_pos R
  have hne : ∑ p : G.Production R, m R p / G.prodChargeFun γ (G.chargedLfp γ m) R p ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hharm
    exact hΓ.ne' hharm
  have hsum : ∑ p : G.Production R, G.chart γ m R p =
      G.chargedLfp γ m R / G.n R *
        ∑ p : G.Production R, m R p / G.prodChargeFun γ (G.chargedLfp γ m) R p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chart_eq, pricingOutput_apply]
    change m R p * G.chargedLfp γ m R / ((G.n R : ℝ) * G.prodChargeFun γ _ R p) = _
    field_simp
  rw [hsum]
  conv_lhs => rw [hharm]
  field_simp

/-- On a productive skeleton, at a positive charge and a share vector, each descent term is at most
the production's solved charge. -/
theorem mult_mul_chargedLfp_le (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) (p : G.Production R) (S : V) :
    (G.mult R p S : ℝ) * G.chargedLfp γ m S ≤ G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  rw [prodChargeFun_apply]
  have h1 := hγ R p
  have h2 := Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ) * G.chargedLfp γ m T)
    (fun T _ => mul_nonneg (Nat.cast_nonneg _) (chargedLfp_pos_of_isShareVector hG hγ hm T).le)
    (Finset.mem_univ S)
  linarith

/-- **The killed chain through the pricing output.** `J̃(R,S) = Σ_p P(p|R)·c_p(S)·Γ̄(S)/Γ̄(p)`. Here
`G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem killedChain_apply (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R S : V) :
    G.killedChain γ m R S = ∑ p : G.Production R, G.chart γ m R p *
      ((G.mult R p S : ℝ) * G.chargedLfp γ m S /
        G.prodChargeFun γ (G.chargedLfp γ m) R p) := by
  have h := G.solverJacobian_apply_chart hG γ m hγ hm R S
  rw [killedChain, Matrix.diagConj_apply, h, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hR := (chargedLfp_pos_of_isShareVector hG hγ hm R).ne'
  have hp := (prodChargeFun_chargedLfp_pos hG hγ hm R p).ne'
  field_simp

/-- The entries of the killed chain are nonnegative. Here `G` is productive, `γ` a positive charge
and `m` a share vector. -/
theorem killedChain_nonneg (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R S : V) : 0 ≤ G.killedChain γ m R S := by
  rw [killedChain_apply hG hγ hm]
  refine Finset.sum_nonneg fun p _ => mul_nonneg (Skeleton.chart_pos_of_isShareVector hG hγ hm R
    p).le ?_
  have := (chargedLfp_pos_of_isShareVector hG hγ hm S).le
  have := (prodChargeFun_chargedLfp_pos hG hγ hm R p).le
  positivity

/-- The entries of the killed chain are at most one. Here `G` is productive, `γ` a positive charge
and `m` a share vector. -/
theorem killedChain_le_one (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R S : V) : G.killedChain γ m R S ≤ 1 := by
  rw [killedChain_apply hG hγ hm, ← sum_chart_eq_one hG hγ hm R]
  refine Finset.sum_le_sum fun p _ => ?_
  have hc := Skeleton.chart_pos_of_isShareVector hG hγ hm R p
  have hp := prodChargeFun_chargedLfp_pos hG hγ hm R p
  have : (G.mult R p S : ℝ) * G.chargedLfp γ m S /
      G.prodChargeFun γ (G.chargedLfp γ m) R p ≤ 1 :=
    (div_le_one hp).2 (mult_mul_chargedLfp_le hG hγ hm R p S)
  nlinarith

/-- **The row sums of the killed chain**: `Σ_S J̃(R,S) = 1 - ℓ(R)`. Here `G` is productive, `γ` a
positive charge and `m` a share vector. -/
theorem sum_killedChain (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) :
    ∑ S, G.killedChain γ m R S = 1 - G.rootLeak γ m R := by
  simp only [killedChain_apply hG hγ hm]
  rw [Finset.sum_comm, rootLeak, ← sum_chart_eq_one hG hγ hm R, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := (prodChargeFun_chargedLfp_pos hG hγ hm R p).ne'
  have hs : ∑ S, (G.mult R p S : ℝ) * G.chargedLfp γ m S =
      G.prodChargeFun γ (G.chargedLfp γ m) R p - γ R p := by
    rw [prodChargeFun_apply]; ring
  rw [← Finset.mul_sum, ← Finset.sum_div, hs]
  field_simp

/-- **The root leak is positive**, because the charge `γ` is. Here `G` is productive and `m` a share
vector. -/
theorem rootLeak_pos (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) : 0 < G.rootLeak γ m R := by
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
  exact Finset.sum_pos (fun p _ => div_pos (mul_pos (Skeleton.chart_pos_of_isShareVector hG hγ hm R
    p) (hγ R p))
    (prodChargeFun_chargedLfp_pos hG hγ hm R p)) Finset.univ_nonempty

/-- The row sums of the killed chain are at most one. Here `G` is productive, `γ` a positive charge
and `m` a share vector. -/
theorem sum_killedChain_le_one (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) : ∑ S, G.killedChain γ m R S ≤ 1 := by
  rw [sum_killedChain hG hγ hm]
  linarith [rootLeak_pos hG hγ hm R]

/-- **The solver Jacobian and the killed chain have the same radius.** Here `G` is productive, `γ` a
positive charge and `m` a share vector. -/
theorem realRadius_solverJacobian_eq [DecidableEq V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (G.solverJacobian γ m).realRadius = (G.killedChain γ m).realRadius :=
  (Matrix.realRadius_diagConj _ (chargedLfp_pos_of_isShareVector hG hγ hm)).symm

/-- **The leak bound.** If every rule leaks at least `δ`, the solver Jacobian has radius at most `1
- δ`. Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem realRadius_solverJacobian_le_one_sub [DecidableEq V] [Nonempty V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {δ : ℝ}
    (hδ : ∀ R, δ ≤ G.rootLeak γ m R) : (G.solverJacobian γ m).realRadius ≤ 1 - δ := by
  rw [realRadius_solverJacobian_eq hG hγ hm]
  have hrow : ∀ R, ∑ S, G.killedChain γ m R S ≤ 1 - δ := fun R => by
    rw [sum_killedChain hG hγ hm]; linarith [hδ R]
  have hc : 0 ≤ 1 - δ := by
    obtain ⟨R⟩ := ‹Nonempty V›
    have : 0 ≤ ∑ S, G.killedChain γ m R S :=
      Finset.sum_nonneg fun S _ => killedChain_nonneg hG hγ hm R S
    linarith [hrow R]
  refine Matrix.realRadius_le_of_mulVec_le (killedChain_nonneg hG hγ hm) (fun _ => one_pos) hc
    fun R => ?_
  simpa [Matrix.mulVec, dotProduct] using hrow R

/-- **The radius is at most one minus the least leak.** Some rule `R₀` leaks least, and the solver
Jacobian has radius at most `1 - ℓ(R₀) < 1`. Here `G` is productive, `γ` a positive charge and `m` a
share vector. -/
theorem exists_min_rootLeak_realRadius_le [DecidableEq V] [Nonempty V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ∃ R₀, (∀ R, G.rootLeak γ m R₀ ≤ G.rootLeak γ m R) ∧
      (G.solverJacobian γ m).realRadius ≤ 1 - G.rootLeak γ m R₀ ∧
      1 - G.rootLeak γ m R₀ < 1 := by
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min (G.rootLeak γ m)
  exact ⟨R₀, hR₀, realRadius_solverJacobian_le_one_sub hG hγ hm hR₀,
    by linarith [rootLeak_pos hG hγ hm R₀]⟩

/-- **The radii of the solver Jacobians along share vectors accumulate at one** iff some
subsequential limit of the killed chains has a closed class without leak. Here `G` is productive and
`γ` a positive charge. -/
theorem frequently_lt_realRadius_solverJacobian_iff [DecidableEq V] [Nonempty V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {ms : ℕ → G.ProdFun}
    (hms : ∀ n, G.IsShareVector (ms n)) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, 1 - ε < (G.solverJacobian γ (ms n)).realRadius) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A' : Matrix V V ℝ,
        Filter.Tendsto (fun n => G.killedChain γ (ms (φ n))) Filter.atTop (nhds A') ∧
          A'.HasLeaklessClass := by
  simp only [realRadius_solverJacobian_eq hG hγ (hms _)]
  exact Matrix.frequently_lt_realRadius_iff (fun n => killedChain_nonneg hG hγ (hms n))
    (fun n => sum_killedChain_le_one hG hγ (hms n))

/-- **The limsup criterion at the solver.** `limsup ρ(J_n) = 1` iff some subsequential limit of the
killed chains has a closed class without leak. Here `G` is productive, `γ` a positive charge and
every `ms n` is a share vector. -/
theorem limsup_realRadius_solverJacobian_eq_one_iff [DecidableEq V] [Nonempty V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {ms : ℕ → G.ProdFun}
    (hms : ∀ n, G.IsShareVector (ms n)) :
    Filter.limsup (fun n => (G.solverJacobian γ (ms n)).realRadius) Filter.atTop = 1 ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A' : Matrix V V ℝ,
        Filter.Tendsto (fun n => G.killedChain γ (ms (φ n))) Filter.atTop (nhds A') ∧
          A'.HasLeaklessClass := by
  simp only [realRadius_solverJacobian_eq hG hγ (hms _)]
  exact Matrix.limsup_realRadius_eq_one_iff (fun n => killedChain_nonneg hG hγ (hms n))
    (fun n => sum_killedChain_le_one hG hγ (hms n))

/-- **The limit criterion at the solver.** `ρ(J_n) → 1` iff every subsequential limit of the killed
chains has a closed class without leak. Here `G` is productive, `γ` a positive charge and every `ms
n` is a share vector. -/
theorem tendsto_realRadius_solverJacobian_one_iff [DecidableEq V] [Nonempty V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {ms : ℕ → G.ProdFun}
    (hms : ∀ n, G.IsShareVector (ms n)) :
    Filter.Tendsto (fun n => (G.solverJacobian γ (ms n)).realRadius) Filter.atTop (nhds 1) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ A' : Matrix V V ℝ,
        Filter.Tendsto (fun n => G.killedChain γ (ms (φ n))) Filter.atTop (nhds A') →
          A'.HasLeaklessClass := by
  simp only [realRadius_solverJacobian_eq hG hγ (hms _)]
  exact Matrix.tendsto_realRadius_one_iff (fun n => killedChain_nonneg hG hγ (hms n))
    (fun n => sum_killedChain_le_one hG hγ (hms n))

/-- **The production form of a limit class.** Along a subsequence of share vectors, let the chart
`P(p|R)`, the descent fractions `c_p(S)Γ̄(S)/Γ̄(p)` and the root fractions `γ(p)/Γ̄(p)` all
converge, to `P`, `a` and `l`. Then the killed chains converge to `J̃*(R,S) = Σ_p P(R,p)·a(R,p,S)`,
and a set `C` keeps the whole mass of each of its rows in `J̃*` iff, at every `R ∈ C`, every
production of positive limit probability has root fraction `0` and sends its whole descent mass into
`C`. Here `G` is productive and `γ` a positive charge. -/
theorem killedChain_limit_production_form (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    {ms : ℕ → G.ProdFun} (hms : ∀ n, G.IsShareVector (ms n)) {φ : ℕ → ℕ}
    {P l : ∀ R, G.Production R → ℝ} {a : ∀ R, G.Production R → V → ℝ}
    (hP : ∀ R p, Filter.Tendsto (fun n => G.chart γ (ms (φ n)) R p) Filter.atTop (nhds (P R p)))
    (ha : ∀ R p S, Filter.Tendsto (fun n => (G.mult R p S : ℝ) * G.chargedLfp γ (ms (φ n)) S /
      G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p) Filter.atTop (nhds (a R p S)))
    (hl : ∀ R p, Filter.Tendsto (fun n => γ R p /
      G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p) Filter.atTop (nhds (l R p))) :
    Filter.Tendsto (fun n => G.killedChain γ (ms (φ n))) Filter.atTop
      (nhds (Matrix.of fun R S => ∑ p, P R p * a R p S)) ∧
    ∀ C : Finset V, (∀ R ∈ C, ∑ S ∈ C, (Matrix.of fun R S => ∑ p, P R p * a R p S) R S = 1) ↔
      ∀ R ∈ C, ∀ p, 0 < P R p → l R p = 0 ∧ ∑ S ∈ C, a R p S = 1 := by
  refine ⟨tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun S => ?_, fun C => ?_⟩
  · have : (fun n => G.killedChain γ (ms (φ n)) R S) = fun n => ∑ p : G.Production R,
        G.chart γ (ms (φ n)) R p * ((G.mult R p S : ℝ) * G.chargedLfp γ (ms (φ n)) S /
          G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p) :=
      funext fun n => killedChain_apply hG hγ (hms (φ n)) R S
    simp only [Matrix.of_apply]
    change Filter.Tendsto (fun n => G.killedChain γ (ms (φ n)) R S) _ _
    rw [this]
    exact tendsto_finsetSum _ fun p _ => (hP R p).mul (ha R p S)
  · simp only [Matrix.of_apply]
    refine forall_congr' fun R => forall_congr' fun _ => ?_
    have hP0 : ∀ p, 0 ≤ P R p := fun p =>
      ge_of_tendsto (hP R p) (Filter.Eventually.of_forall fun n =>
        (Skeleton.chart_pos_of_isShareVector hG hγ (hms (φ n)) R p).le)
    have hP1 : ∑ p, P R p = 1 := by
      refine tendsto_nhds_unique (tendsto_finsetSum _ fun p _ => hP R p) ?_
      simp only [sum_chart_eq_one hG hγ (hms _)]
      exact tendsto_const_nhds
    have ha0 : ∀ p S, 0 ≤ a R p S := fun p S =>
      ge_of_tendsto (ha R p S) (Filter.Eventually.of_forall fun n => by
        have := (chargedLfp_pos_of_isShareVector hG hγ (hms (φ n)) S).le
        have := (prodChargeFun_chargedLfp_pos hG hγ (hms (φ n)) R p).le
        positivity)
    have hl0 : ∀ p, 0 ≤ l R p := fun p =>
      ge_of_tendsto (hl R p) (Filter.Eventually.of_forall fun n => by
        have := (prodChargeFun_chargedLfp_pos hG hγ (hms (φ n)) R p).le
        have := (hγ R p).le
        positivity)
    have hla : ∀ p, l R p + ∑ S, a R p S = 1 := fun p => by
      refine tendsto_nhds_unique ((hl R p).add (tendsto_finsetSum _ fun S _ => ha R p S)) ?_
      have hconst : ∀ n, γ R p / G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p +
          ∑ S, (G.mult R p S : ℝ) * G.chargedLfp γ (ms (φ n)) S /
            G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p = 1 := fun n => by
        have hp := (prodChargeFun_chargedLfp_pos hG hγ (hms (φ n)) R p).ne'
        rw [← Finset.sum_div, ← add_div]
        have : γ R p + ∑ S, (G.mult R p S : ℝ) * G.chargedLfp γ (ms (φ n)) S =
            G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p := by
          rw [prodChargeFun_apply]
        rw [this, div_self hp]
      simp only [hconst]
      exact tendsto_const_nhds
    exact Finset.sum_mixture_eq_one_iff hP0 hP1 ha0 hl0 hla C

end Skeleton

end PricedGrammars
