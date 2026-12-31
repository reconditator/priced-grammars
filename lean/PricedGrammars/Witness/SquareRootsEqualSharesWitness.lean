/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# Square roots at equal shares and rational charges

On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | a` (`BranchingDivergence.treeSkeleton`), at a positive
charge `γ` (the charge `a_c` of the exit, `ℓ` of the doubled loop) and positive shares
(`m_a` of the exit, `m_ℓ` of the loop), the least fixed point of the charged operator is the
positive root of the quadratic `2m_a·x² + B·x − 2a_c·ℓ = 0`, `B = m_a·ℓ + m_ℓ·a_c − 4a_c`:

`Γ̄(A) = (−B + √(B² + 16·m_a·a_c·ℓ)) / (4m_a)`.

At equal shares it reads `Γ̄(A) = ((3a_c − ℓ) + √(ℓ² + 10a_c·ℓ + 9a_c²)) / 4`. At the charges
`a_c = s − 1`, `ℓ = 9 − s` (`1 < s < 9`) the square root is `8√s` and `Γ̄(A) = s − 3 + 2√s`.
For rationals `d, t` with `t > 0` and `1 < d·t² < 9`, take `s = d·t²`: the charges are rational
and `Γ̄(A) = (d·t² − 3) + 2t·√d`. Such a `t` exists for every rational `d > 0`.

The square-roots grammar at equal shares puts these rules side by side: rules `S, A_1, …, A_n`,
`S → ⟨A_1⟩…⟨A_n⟩` written twice, `A_i → ⟨A_i⟩⟨A_i⟩ | a`, every production at share one, the charge
`1` at `S` and `(d_i·t_i² − 1, 9 − d_i·t_i²)` on the exit and the loop at `A_i`. For rationals
`d_i, t_i` with `t_i > 0` and `1 < d_i·t_i² < 9`, its solved charge at `S` is the rational number
`1 + Σ_i (d_i·t_i² − 3)` plus `Σ_i 2t_i·√d_i`: a rational combination of `1` and the `√d_i`.

## Main definitions

* `SquareRootsEqualSharesWitness.treeSolvedCharge` — the closed form
  `(−B + √(B² + 16·m_a·a_c·ℓ)) / (4m_a)`.
* `SquareRootsEqualSharesWitness.rationalCharge` — the charge `(d·t² − 1, 9 − d·t²)` on the
  one-rule skeleton.
* `SquareRootsEqualSharesWitness.graph` — the skeleton of the square-roots grammar at equal
  shares on `Fin (n + 1)`.
* `SquareRootsEqualSharesWitness.charge` — its charge from two families `d, t` of rationals.

## Main results

* `SquareRootsEqualSharesWitness.chargedLfp_treeSkeleton` — on `A → ⟨A⟩⟨A⟩ | a`, at every
  positive charge and all positive shares, the least fixed point is `treeSolvedCharge`.
* `SquareRootsEqualSharesWitness.chargedLfp_treeSkeleton_equalShares` — the same at equal
  shares: `((3a_c − ℓ) + √(ℓ² + 10a_c·ℓ + 9a_c²)) / 4`.
* `SquareRootsEqualSharesWitness.chargedLfp_rationalCharge` — at equal shares and the rational
  charge `(d·t² − 1, 9 − d·t²)` (`t > 0`, `1 < d·t² < 9`): `Γ̄(A) = (d·t² − 3) + 2t·√d`.
* `SquareRootsEqualSharesWitness.exists_rat_window` — every rational `d > 0` has a rational
  `t > 0` with `1 < d·t² < 9`.
* `SquareRootsEqualSharesWitness.graph_isAdmissibleGrammar` — the square-roots grammar at equal
  shares is admissible at the start `S` and its charge when `t_i > 0` and `1 < d_i·t_i² < 9` for
  every `i`.
* `SquareRootsEqualSharesWitness.chargedLfp_succ` — under the same conditions on `d, t`,
  `Γ̄(A_i) = (d_i·t_i² − 3) + 2t_i·√d_i` for `i ≥ 1`.
* `SquareRootsEqualSharesWitness.chargedLfp_start` — under the same conditions,
  `Γ̄(S) = q + Σ_{i ≥ 1} 2t_i·√d_i` with the rational `q = 1 + Σ_{i ≥ 1} (d_i·t_i² − 3)`.
* `SquareRootsEqualSharesWitness.chargedLfp_start_le_iff` — under the same conditions,
  `Γ̄(S) ≤ q + k` exactly when `Σ_{i ≥ 1} 2t_i·√d_i ≤ k`, for every real `k`.

## Modeling decisions

* The one-rule skeleton is `BranchingDivergence.treeSkeleton`: production `true` is the doubled
  loop, production `false` the exit; its cost field is zero and never read by the charged
  objects. A charge and shares on it are arbitrary functions on productions; the general
  identity assumes positivity only (`IsPositiveCharge`, `IsUnnormalizedShares`), so it covers
  every share vector and every unnormalised positive shares.
* "Equal shares" is the library's `equalShares` (share one on every production).
* Rational charges are written as casts of rational expressions in `d` and `t`, so their
  rationality is visible in the type of the definitions.
* In the square-roots grammar the families `d t : ℕ → ℚ` are read at `1, …, n` (rule `i ≥ 1`
  is `A_i`); their values at `0` are never used. The hypothesis on `d, t` is taken over every
  index for brevity. At `S` both productions reference every `A_i` once; at `A_i` the loop
  references `A_i` twice and the exit nothing.

## Scope

The general identity is proved on the one-rule skeleton `A → ⟨A⟩⟨A⟩ | a` only, at every
positive charge and positive shares; the square-roots grammar is one witness family, at equal
shares and one charge per pair of families `d, t`. The module states no complexity result and
no reduction: comparing a rational combination of square roots of rationals with a rational is a
sum-of-square-roots comparison, named here only. Bit sizes of `t` and of the charges are not
stated.

## Tags

solved charge, square root, equal shares, sum of square roots, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace SquareRootsEqualSharesWitness

open Skeleton BranchingDivergence

/-! ### The general identity on the one-rule skeleton -/

/-- **The closed form of the solved charge** of `A → ⟨A⟩⟨A⟩ | a` at exit charge `a`, loop charge
`l`, exit share `ma` and loop share `ml`: the value `(−B + √(B² + 16·ma·a·l)) / (4·ma)`, for
positive `a, l, ma, ml` the positive root of `2·ma·x² + B·x − 2·a·l`, `B = ma·l + ml·a − 4a`; at
`ma = 0` the value is `0`. -/
def treeSolvedCharge (a l ma ml : ℝ) : ℝ :=
  (-(ma * l + ml * a - 4 * a) + √((ma * l + ml * a - 4 * a) ^ 2 + 16 * ma * a * l)) / (4 * ma)

/-- The closed form is positive and solves the fixed-point equation `x = 2 / (ml/(l + 2x) + ma/a)`
of the one-rule skeleton, for positive charges `a, l` and positive shares `ma, ml`. -/
theorem treeSolvedCharge_spec {a l ma ml : ℝ} (ha : 0 < a) (hl : 0 < l) (hma : 0 < ma)
    (hml : 0 < ml) :
    0 < treeSolvedCharge a l ma ml ∧
      2 / (ml * (l + 2 * treeSolvedCharge a l ma ml)⁻¹ + ma * a⁻¹)
        = treeSolvedCharge a l ma ml := by
  set B := ma * l + ml * a - 4 * a with hB
  set D := B ^ 2 + 16 * ma * a * l with hD
  have hD0 : 0 ≤ D := by positivity
  have hs : √D ^ 2 = D := Real.sq_sqrt hD0
  have hs0 : 0 ≤ √D := Real.sqrt_nonneg D
  have hBlt : B < √D := by
    have : B ^ 2 < √D ^ 2 := by rw [hs]; nlinarith [mul_pos (mul_pos hma ha) hl]
    exact (abs_lt.1 (abs_lt_of_sq_lt_sq this hs0)).2
  have hx : treeSolvedCharge a l ma ml = (-B + √D) / (4 * ma) := rfl
  have hxpos : 0 < treeSolvedCharge a l ma ml := by
    rw [hx]; exact div_pos (by linarith) (by positivity)
  refine ⟨hxpos, ?_⟩
  set x := treeSolvedCharge a l ma ml with hxdef
  have hquad : 2 * ma * x ^ 2 + B * x - 2 * a * l = 0 := by
    have h4 : 4 * ma * x = -B + √D := by rw [hx]; field_simp
    have : (4 * ma * x + B) ^ 2 = D := by rw [h4, show -B + √D + B = √D by ring, hs]
    have h8 : 8 * ma * (2 * ma * x ^ 2 + B * x - 2 * a * l) = 0 := by
      rw [hD] at this; linear_combination this
    have := mul_eq_zero.1 h8
    rcases this with h | h
    · exfalso; linarith
    · exact h
  have hlx : 0 < l + 2 * x := by linarith
  have hden : 0 < ml * (l + 2 * x)⁻¹ + ma * a⁻¹ := by positivity
  rw [div_eq_iff hden.ne']
  field_simp
  rw [hB] at hquad
  linear_combination (-1 : ℝ) * hquad

/-- The charged operator of `A → ⟨A⟩⟨A⟩ | a` at a constant vector `x`:
`2 / (m_ℓ/(ℓ + 2x) + m_a/a_c)`, with `a_c, ℓ` the charges and `m_a, m_ℓ` the shares of the exit and
the loop. -/
theorem chargedPhiAtShares_treeSkeleton (γ m : treeSkeleton.ProdFun) (x : ℝ) :
    treeSkeleton.chargedPhiAtShares γ m (fun _ => x) ()
      = 2 / (m () true * (γ () true + 2 * x)⁻¹ + m () false * (γ () false)⁻¹) := by
  rw [chargedPhiAtShares, treeSkeleton_n]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, m () p * (treeSkeleton.prodCharge γ (fun _ => x) p)⁻¹ = _
  rw [Fintype.sum_bool]
  simp [prodCharge, Finset.univ_unique]

/-- **The general identity.** On `A → ⟨A⟩⟨A⟩ | a`, at every positive charge and all positive
shares, the least fixed point of the charged operator is the closed form `treeSolvedCharge` of
the exit charge, the loop charge, the exit share and the loop share. -/
theorem chargedLfp_treeSkeleton {γ m : treeSkeleton.ProdFun} (hγ : treeSkeleton.IsPositiveCharge γ)
    (hm : treeSkeleton.IsUnnormalizedShares m) :
    treeSkeleton.chargedLfp γ m ()
      = treeSolvedCharge (γ () false) (γ () true) (m () false) (m () true) := by
  have hspec := treeSolvedCharge_spec (hγ () false) (hγ () true) (hm () false) (hm () true)
  have hfix : treeSkeleton.IsNonnegFixedPoint γ m
      (fun _ => treeSolvedCharge (γ () false) (γ () true) (m () false) (m () true)) := by
    refine ⟨fun _ => hspec.1.le, fun R => ?_⟩
    cases R
    rw [chargedPhiAtShares_treeSkeleton]
    exact hspec.2
  rw [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hfix]

/-- **The general identity at equal shares**: at every positive charge, the solved charge of
`A → ⟨A⟩⟨A⟩ | a` is `((3a_c − ℓ) + √(ℓ² + 10a_c·ℓ + 9a_c²)) / 4`, with `a_c` the exit charge
and `ℓ` the loop charge. -/
theorem chargedLfp_treeSkeleton_equalShares {γ : treeSkeleton.ProdFun}
    (hγ : treeSkeleton.IsPositiveCharge γ) :
    treeSkeleton.chargedLfp γ treeSkeleton.equalShares ()
      = ((3 * γ () false - γ () true)
          + √(γ () true ^ 2 + 10 * γ () false * γ () true + 9 * γ () false ^ 2)) / 4 := by
  rw [chargedLfp_treeSkeleton hγ isShareVector_equalShares.1, treeSolvedCharge]
  simp only [equalShares, unitCharge]
  ring_nf

/-! ### Rational charges -/

/-- At `1 < s < 9` the value `s − 3 + 2√s` is positive and solves the fixed-point equation of
the one-rule skeleton at equal shares, exit charge `s − 1` and loop charge `9 − s`. -/
theorem window_spec {s : ℝ} (h1 : 1 < s) (h9 : s < 9) :
    0 < s - 3 + 2 * √s ∧
      2 / (1 * (9 - s + 2 * (s - 3 + 2 * √s))⁻¹ + 1 * (s - 1)⁻¹) = s - 3 + 2 * √s := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ s = r ^ 2 :=
    ⟨√s, Real.sqrt_nonneg s, (Real.sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq hr0] at *
  have hr1 : 1 < r := by nlinarith
  have hy : 0 < r ^ 2 - 3 + 2 * r := by nlinarith
  refine ⟨hy, ?_⟩
  have hl : 0 < 9 - r ^ 2 + 2 * (r ^ 2 - 3 + 2 * r) := by nlinarith
  have ha : 0 < r ^ 2 - 1 := by linarith
  have hden : 0 < 1 * (9 - r ^ 2 + 2 * (r ^ 2 - 3 + 2 * r))⁻¹ + 1 * (r ^ 2 - 1)⁻¹ := by
    positivity
  rw [div_eq_iff hden.ne']
  field_simp
  ring

/-- **The rational charge** `(d·t² − 1, 9 − d·t²)` on `A → ⟨A⟩⟨A⟩ | a`: `d·t² − 1` on the
exit, `9 − d·t²` on the doubled loop. -/
def rationalCharge (d t : ℚ) : treeSkeleton.ProdFun := fun _ p =>
  if (show Bool from p) then ((9 - d * t ^ 2 : ℚ) : ℝ) else ((d * t ^ 2 - 1 : ℚ) : ℝ)

/-- With `t > 0`, the square root of `d·t²` is `t·√d`. -/
theorem sqrt_mul_sq {d t : ℝ} (ht : 0 < t) : √(d * t ^ 2) = t * √d := by
  rw [Real.sqrt_mul' d (by positivity), Real.sqrt_sq ht.le, mul_comm]

/-- **Square roots at equal shares and rational charges.** For rationals `d, t` with `t > 0`
and `1 < d·t² < 9`, the solved charge of `A → ⟨A⟩⟨A⟩ | a` at equal shares and the rational
charge `(d·t² − 1, 9 − d·t²)` is the rational `d·t² − 3` plus `2t·√d`. -/
theorem chargedLfp_rationalCharge {d t : ℚ} (ht : 0 < t) (h1 : 1 < d * t ^ 2)
    (h9 : d * t ^ 2 < 9) :
    treeSkeleton.chargedLfp (rationalCharge d t) treeSkeleton.equalShares ()
      = ((d * t ^ 2 - 3 : ℚ) : ℝ) + 2 * (t : ℝ) * √(d : ℝ) := by
  have h1' : (1 : ℝ) < (d : ℝ) * (t : ℝ) ^ 2 := by exact_mod_cast h1
  have h9' : (d : ℝ) * (t : ℝ) ^ 2 < 9 := by exact_mod_cast h9
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hspec := window_spec h1' h9'
  have hγ : treeSkeleton.IsPositiveCharge (rationalCharge d t) := by
    intro R p
    cases p <;> simp [rationalCharge] <;> linarith
  have hfix : treeSkeleton.IsNonnegFixedPoint (rationalCharge d t) treeSkeleton.equalShares
      (fun _ => (d : ℝ) * (t : ℝ) ^ 2 - 3 + 2 * √((d : ℝ) * (t : ℝ) ^ 2)) := by
    refine ⟨fun _ => hspec.1.le, fun R => ?_⟩
    cases R
    rw [chargedPhiAtShares_treeSkeleton]
    simp only [rationalCharge, equalShares, unitCharge, if_true, Bool.false_eq_true, if_false]
    push_cast
    exact hspec.2
  rw [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ isShareVector_equalShares.1 hfix,
    sqrt_mul_sq ht']
  push_cast
  ring

/-- **A rational window exists**: every rational `d > 0` has a rational `t > 0` with
`1 < d·t² < 9`. -/
theorem exists_rat_window {d : ℚ} (hd : 0 < d) :
    ∃ t : ℚ, 0 < t ∧ 1 < d * t ^ 2 ∧ d * t ^ 2 < 9 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd'
  obtain ⟨t, h1, h2⟩ := exists_rat_btwn (show 1 / √(d : ℝ) < 3 / √(d : ℝ) by
    exact div_lt_div_of_pos_right (by norm_num) hs)
  have hsq : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd'.le
  have htpos : (0 : ℝ) < t := lt_trans (by positivity) h1
  have hl : 1 < √(d : ℝ) * t := by rwa [div_lt_iff₀' hs] at h1
  have hu : √(d : ℝ) * t < 3 := by rwa [lt_div_iff₀' hs] at h2
  refine ⟨t, by exact_mod_cast htpos, ?_, ?_⟩
  · have : (1 : ℝ) < d * (t : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  · have : (d : ℝ) * (t : ℝ) ^ 2 < 9 := by nlinarith
    exact_mod_cast this

/-! ### The square-roots grammar at equal shares -/

variable (n : ℕ) (d t : ℕ → ℚ)

/-- **The skeleton of the square-roots grammar at equal shares** on `Fin (n + 1)`: at the start
`S` (rule `0`) both productions reference every other rule once; at `A_i` (`i ≥ 1`) production
`true` references `A_i` twice and production `false` references nothing. The cost field is
zero. -/
def graph : Skeleton (Fin (n + 1)) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i p j := if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 0 else 1)
    else (if p ∧ j = i then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge** of the square-roots grammar at equal shares: for families `d, t` of rationals,
`1` on both productions of `S`; `9 − d_i·t_i²` on the loop and `d_i·t_i² − 1` on the exit of `A_i`.
-/
def charge : (graph n).ProdFun := fun i p =>
  if (i : ℕ) = 0 then 1 else
    if (show Bool from p) then ((9 - d i * t i ^ 2 : ℚ) : ℝ) else ((d i * t i ^ 2 - 1 : ℚ) : ℝ)

/-- The closed form of the solved charge: `(d_i·t_i² − 3) + 2√(d_i·t_i²)` at `A_i`, which is
`(d_i·t_i² − 3) + 2t_i·√d_i` when `t_i > 0`, and at `S` the number `1` plus the sum of these values
over `i ≥ 1`, for the square-roots grammar at equal shares and families `d, t` of rationals. -/
def sol : Fin (n + 1) → ℝ := fun i =>
  if (i : ℕ) = 0 then
    1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0
      else (d j : ℝ) * (t j : ℝ) ^ 2 - 3 + 2 * √((d j : ℝ) * (t j : ℝ) ^ 2))
  else (d i : ℝ) * (t i : ℝ) ^ 2 - 3 + 2 * √((d i : ℝ) * (t i : ℝ) ^ 2)

variable {n d t}

/-- Every rule of the square-roots skeleton at equal shares has two productions. -/
theorem graph_n (i : Fin (n + 1)) : (graph n).n i = 2 := Fintype.card_bool

/-- Every rule of the square-roots skeleton at equal shares is reachable from the start `S`. -/
theorem graph_isPreconditioned : (graph n).IsPreconditioned 0 := by
  intro i
  by_cases hi : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext hi]
    exact CountFlow.UsedReaches.refl
  · refine CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show Bool from true) trivial ?_
    simp [graph, hi]

/-- The charge of the square-roots grammar at equal shares is positive on every production when
`t_i > 0` and `1 < d_i·t_i² < 9` for every `i`. -/
theorem charge_pos (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (graph n).IsPositiveCharge (charge n d t) := by
  intro i p
  have h1 : (1 : ℝ) < (d i : ℝ) * (t i : ℝ) ^ 2 := by exact_mod_cast (hdt i).2.1
  have h9 : (d i : ℝ) * (t i : ℝ) ^ 2 < 9 := by exact_mod_cast (hdt i).2.2
  simp only [charge]
  split_ifs <;> push_cast <;> linarith

/-- At a vector `x` and the charge `charge` of the square-roots grammar at equal shares, a
production of `S` has charge `1 + Σ_{j ≥ 1} x(A_j)`. -/
theorem prodCharge_start (x : Fin (n + 1) → ℝ) (b : Bool) :
    (graph n).prodCharge (charge n d t) x (R := (0 : Fin (n + 1))) b
      = 1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else x j) := by
  simp only [prodCharge, graph, charge]
  simp only [Fin.val_zero, if_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul]

/-- At a vector `x` and the charge `charge` of the square-roots grammar at equal shares, the loop of
`A_i` has charge `9 − d_i·t_i² + 2x(A_i)` and the exit has charge `d_i·t_i² − 1`. -/
theorem prodCharge_succ (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) (b : Bool) :
    (graph n).prodCharge (charge n d t) x (R := i) b
      = if b then (9 - (d i : ℝ) * (t i : ℝ) ^ 2) + 2 * x i
        else (d i : ℝ) * (t i : ℝ) ^ 2 - 1 := by
  simp only [prodCharge, graph, charge, hi, if_false]
  cases b <;> simp

/-- The closed form is positive at every rule. Here the grammar is the square-roots grammar at equal
shares, and `t_i > 0` and `1 < d_i·t_i² < 9` for every `i`. -/
theorem sol_pos (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9)
    (i : Fin (n + 1)) : 0 < sol n d t i := by
  have hA : ∀ j : ℕ, 0 < (d j : ℝ) * (t j : ℝ) ^ 2 - 3 + 2 * √((d j : ℝ) * (t j : ℝ) ^ 2) :=
    fun j => (window_spec (by exact_mod_cast (hdt j).2.1) (by exact_mod_cast (hdt j).2.2)).1
  unfold sol
  split_ifs with h
  · have : 0 ≤ ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then (0 : ℝ)
        else (d j : ℝ) * (t j : ℝ) ^ 2 - 3 + 2 * √((d j : ℝ) * (t j : ℝ) ^ 2)) :=
      Finset.sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, (hA j).le]
    linarith
  · exact hA i

/-- **The closed form is a fixed point** of the charged operator at the charge `charge` and equal
shares. Here the grammar is the square-roots grammar at equal shares, and `t_i > 0` and
`1 < d_i·t_i² < 9` for every `i`. -/
theorem isNonnegFixedPoint_sol (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (graph n).IsNonnegFixedPoint (charge n d t) (graph n).equalShares (sol n d t) := by
  refine ⟨fun i => (sol_pos hdt i).le, fun i => ?_⟩
  rw [chargedPhiAtShares, graph_n]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, (graph n).equalShares i p *
    ((graph n).prodCharge (charge n d t) (sol n d t) (R := i) p)⁻¹ = sol n d t i
  rw [Fintype.sum_bool]
  simp only [equalShares, unitCharge, one_mul]
  by_cases h0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext h0
    rw [prodCharge_start, prodCharge_start]
    have hsum : ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else sol n d t j)
        = ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0
          else (d j : ℝ) * (t j : ℝ) ^ 2 - 3 + 2 * √((d j : ℝ) * (t j : ℝ) ^ 2)) :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : (j : ℕ) = 0
        · simp [hj]
        · simp [hj, sol]
    rw [hsum]
    have hpos := sol_pos (n := n) hdt 0
    simp only [sol, Fin.val_zero, if_true] at hpos ⊢
    field_simp
    ring
  · rw [prodCharge_succ _ _ h0, prodCharge_succ _ _ h0]
    simp only [if_true, Bool.false_eq_true, if_false, sol, h0]
    have := (window_spec (s := (d i : ℝ) * (t i : ℝ) ^ 2) (by exact_mod_cast (hdt i).2.1)
      (by exact_mod_cast (hdt i).2.2)).2
    simpa only [one_mul, Nat.cast_ofNat, add_comm] using this

/-- **The square-roots grammar at equal shares is admissible** at the start `S` and its charge when
`t_i > 0` and `1 < d_i·t_i² < 9` for every `i`. -/
theorem graph_isAdmissibleGrammar (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (graph n).IsAdmissibleGrammar 0 (charge n d t) :=
  ⟨graph_isPreconditioned,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint (charge_pos hdt)
      isShareVector_equalShares (isNonnegFixedPoint_sol hdt),
    fun R _ p => charge_pos hdt R p⟩

/-- **The least fixed point is the closed form** at the charge `charge` and equal shares. Here the
grammar is the square-roots grammar at equal shares, and `t_i > 0` and `1 < d_i·t_i² < 9` for every
`i`. -/
theorem chargedLfp_eq_sol (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (graph n).chargedLfp (charge n d t) (graph n).equalShares = sol n d t :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (charge_pos hdt)
    isShareVector_equalShares.1 (isNonnegFixedPoint_sol hdt)

/-- **The solved charge at `A_i`** is the rational `d_i·t_i² − 3` plus `2t_i·√d_i`, for `i ≥ 1`.
Here the grammar is the square-roots grammar at equal shares and the charge `charge`, and `t_i > 0`
and `1 < d_i·t_i² < 9` for every `i`. -/
theorem chargedLfp_succ (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9)
    (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) :
    (graph n).chargedLfp (charge n d t) (graph n).equalShares i
      = ((d i * t i ^ 2 - 3 : ℚ) : ℝ) + 2 * (t i : ℝ) * √(d i : ℝ) := by
  rw [chargedLfp_eq_sol hdt]
  simp only [sol, hi, if_false]
  rw [sqrt_mul_sq (by exact_mod_cast (hdt i).1)]
  push_cast
  ring

/-- **The solved charge at the start is a rational combination of `1` and the `√d_i`**: it is the
rational `1 + Σ_{i ≥ 1} (d_i·t_i² − 3)` plus `Σ_{i ≥ 1} 2t_i·√d_i`. Here the grammar is the
square-roots grammar at equal shares and the charge `charge`, and `t_i > 0` and `1 < d_i·t_i² < 9`
for every `i`. -/
theorem chargedLfp_start (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (graph n).chargedLfp (charge n d t) (graph n).equalShares 0
      = ((1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else d j * t j ^ 2 - 3) : ℚ) : ℝ)
        + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else 2 * (t j : ℝ) * √(d j : ℝ)) := by
  rw [chargedLfp_eq_sol hdt]
  simp only [sol, Fin.val_zero, if_true]
  push_cast
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [hj, if_false]
    rw [sqrt_mul_sq (by exact_mod_cast (hdt j).1)]
    push_cast
    ring

/-- **Comparing the solved charge is comparing a combination of square roots**: with `q` the
rational part of the solved charge at `S`, `Γ̄(S) ≤ q + k` exactly when `Σ_{i ≥ 1} 2t_i·√d_i ≤ k`.
Here `t_i > 0` and `1 < d_i·t_i² < 9` for every `i`. -/
theorem chargedLfp_start_le_iff (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9)
    (k : ℝ) :
    (graph n).chargedLfp (charge n d t) (graph n).equalShares 0
        ≤ ((1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else d j * t j ^ 2 - 3) : ℚ) : ℝ) + k ↔
      ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else 2 * (t j : ℝ) * √(d j : ℝ)) ≤ k := by
  rw [chargedLfp_start hdt]
  constructor <;> intro h <;> linarith

end SquareRootsEqualSharesWitness

end PricedGrammars
