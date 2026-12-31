/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The threshold counting function of a summable weight

Given a weight `p : T → ℝ` on an arbitrary type, the **threshold counting
function** is

    `ν(x) = #{τ : p τ ≥ 1/x}`.

It is the classical object through which the tail structure of `p` is read off:
`ν` grows like a power of `x` exactly when the ordered weights decay like a power
of the rank (a classical fact, not proved in this module).

## Main definitions

* `heavySet p x` — the set `{τ | 1/x ≤ p τ}` of atoms above the threshold.
* `nu p x : ℕ` — the threshold counting function `ν(x)`, the cardinality
  of `heavySet p x`.
* `nuR p x : ℝ` — the guarded real cast of `nu`, `0` for `x ≤ 0`.

## Main results

* `finite_heavySet` — `{τ : 1/x ≤ p τ}` is **finite** for `x > 0`, from
  summability alone. This is the fact that makes every `ncard` below real
  rather than a junk `0`, and it is proved first for exactly that reason.
* `nu_le_self` — the quantitative form `ν(x) ≤ x` for `x > 0`, for a
  nonnegative summable weight of total mass at most `1`.
* `nu_mono` / `nuR_monotone` — monotonicity for a summable weight, stated with the `0 < x`
  guard for `nu` and on all of `ℝ` for `nuR`.
* `measurable_nuR` — measurability, an immediate consequence of monotonicity.
* `ProbabilityTheory.Occupancy.exists_dyadic_level` — a weight in `(0, 1]` lies between `(1/2)^k`
  and twice that, for some `k`.

## Modeling decisions

* **A real weight, summable where it matters.** `p : T → ℝ` lives on an arbitrary type. Summability
  is a hypothesis of finiteness, monotonicity, the bound and measurability; nonnegativity and total
  mass at most one are assumed only by `nu_le_self`.
* **Two spellings.** `nu` is the `ℕ`-valued cardinality and `nuR` its real cast, guarded to `0`
  at `x ≤ 0`, as the implementation notes explain.

## Scope

The module proves finiteness, monotonicity, the bound `ν(x) ≤ x` (for `nu`), and measurability,
and the dyadic bracketing of a weight in `(0, 1]`
(`ProbabilityTheory.Occupancy.exists_dyadic_level`).
The link between power growth of `ν` and power decay of the ordered weights, mentioned in the
introduction, is not proved here, and no asymptotics of `ν` are. No lower bound on `ν` is
proved.

## Implementation notes

Two spellings are provided and they must never be mixed.

* `nu p x : ℕ` is the cardinality itself.
* `nuR p x : ℝ` is the **guarded real cast** `if 0 < x then (nu p x : ℝ) else 0`.

The guard is not cosmetic. For `x ≤ 0` the threshold `1/x` is `≤ 0`, every `τ`
with `p τ ≥ 0` qualifies, and when that set is infinite `Set.ncard` junk-values it
to `0` — so the *unguarded* cast need not be monotone at the sign change. With the
guard, `nuR p` is `Monotone` on all of `ℝ` for summable `p` (hence measurable, which
integrating `u ↦ ν(N/u)` needs), agrees with `nu` on `(0, ∞)`, and is `0` to the left.
The quantitative statements about `nu` carry an explicit `0 < x`: the bound and
monotonicity.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

counting function, threshold, summable weight, regular variation, occupancy
-/

@[expose] public section

open Filter Set

open scoped Topology

namespace ProbabilityTheory.Occupancy

variable {T : Type*} {p : T → ℝ}

/-! ### The definitions -/

/-- The set of atoms of weight at least `1/x`, meant for `x > 0`: at `x = 0` the threshold `1/x`
reads `0`. -/
def heavySet (p : T → ℝ) (x : ℝ) : Set T := {τ | 1 / x ≤ p τ}

/-- **The threshold counting function**, `ν(x) = #{τ : p τ ≥ 1/x}`, read as `0` where that set is
infinite. -/
noncomputable def nu (p : T → ℝ) (x : ℝ) : ℕ := (heavySet p x).ncard

/-- **The guarded real-valued counting function.** Equal to `nu p x` for
`x > 0` and to `0` otherwise; the guard is what makes it monotone (and hence
measurable) on all of `ℝ`. -/
noncomputable def nuR (p : T → ℝ) (x : ℝ) : ℝ := if 0 < x then (nu p x : ℝ) else 0

/-- Membership in `heavySet` unfolds to the threshold inequality. -/
theorem mem_heavySet_iff {x : ℝ} {τ : T} : τ ∈ heavySet p x ↔ 1 / x ≤ p τ := Iff.rfl

/-! ### Finiteness -/

/-- **Finiteness, first.** For `x > 0` only finitely many atoms carry weight
`≥ 1/x`; summability alone gives this, and without it every `ncard` below would
be a junk `0`. -/
theorem finite_heavySet (hsum : Summable p) {x : ℝ} (hx : 0 < x) :
    (heavySet p x).Finite := by
  have hx' : (0 : ℝ) < 1 / x := by positivity
  have h : ∀ᶠ τ in Filter.cofinite, p τ < 1 / x :=
    Filter.Tendsto.eventually_lt_const hx' hsum.tendsto_cofinite_zero
  refine (Filter.eventually_cofinite.1 h).subset ?_
  intro τ hτ
  exact not_lt.2 hτ

/-! ### The basic law of `ν` -/

/-- The threshold sets increase with `x` on `x > 0`. -/
theorem heavySet_subset {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    heavySet p x ⊆ heavySet p y := fun _ hτ =>
  le_trans (one_div_le_one_div_of_le hx hxy) hτ

/-- **Monotonicity of `ν`** for a summable `p` — with the `0 < x` guard, which is genuinely needed:
at `x ≤ 0` the threshold `1/x` is at most `0`, so the threshold set contains every atom with
`p τ ≥ 0` and can be infinite, where `ncard` junks to `0`. -/
theorem nu_mono (hsum : Summable p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    nu p x ≤ nu p y :=
  Set.ncard_le_ncard (heavySet_subset hx hxy) (finite_heavySet hsum (lt_of_lt_of_le hx hxy))

/-- **The quantitative bound `ν(x) ≤ x`**, for a nonnegative summable weight of total mass at most
`1`, at every `x > 0`. -/
theorem nu_le_self (hp0 : ∀ τ, 0 ≤ p τ) (hsum : Summable p) (hle : ∑' τ, p τ ≤ 1)
    {x : ℝ} (hx : 0 < x) : (nu p x : ℝ) ≤ x := by
  have hfin := finite_heavySet hsum hx
  have hcard : nu p x = hfin.toFinset.card := by
    rw [nu, Set.ncard_eq_toFinset_card _ hfin]
  have hmem : ∀ τ ∈ hfin.toFinset, 1 / x ≤ p τ := fun τ hτ => hfin.mem_toFinset.1 hτ
  have h1 : (hfin.toFinset.card : ℝ) * (1 / x) ≤ ∑ τ ∈ hfin.toFinset, p τ := by
    have := Finset.card_nsmul_le_sum hfin.toFinset p (1 / x) hmem
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ τ ∈ hfin.toFinset, p τ ≤ ∑' τ, p τ :=
    hsum.sum_le_tsum _ (fun b _ => hp0 b)
  have key : (hfin.toFinset.card : ℝ) * (1 / x) ≤ 1 := le_trans h1 (le_trans h2 hle)
  rw [mul_one_div, div_le_one hx] at key
  rw [hcard]
  exact key

/-! ### The guarded real form -/

/-- For `x > 0` the guard is inactive and `nuR` is the cast of `nu`. -/
theorem nuR_of_pos {x : ℝ} (hx : 0 < x) : nuR p x = (nu p x : ℝ) := if_pos hx

/-- For `x ≤ 0` the guard fires and `nuR` is `0`. -/
theorem nuR_of_nonpos {x : ℝ} (hx : x ≤ 0) : nuR p x = 0 := if_neg (not_lt.2 hx)

/-- `nuR` is nonnegative everywhere, on both sides of the guard. -/
theorem nuR_nonneg (p : T → ℝ) (x : ℝ) : 0 ≤ nuR p x := by
  rw [nuR]
  split
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- **`nuR` of a summable `p` is monotone on all of `ℝ`** — the payoff of the guard. -/
theorem nuR_monotone (hsum : Summable p) : Monotone (nuR p) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [nuR_of_nonpos hx]
    exact nuR_nonneg p y
  · rw [nuR_of_pos hx, nuR_of_pos (lt_of_lt_of_le hx hxy)]
    exact Nat.cast_le.2 (nu_mono hsum hx hxy)

/-- **Measurability** of `nuR` for a summable `p`, straight from monotonicity — this is what
integrating `u ↦ ν(N/u)` needs. -/
theorem measurable_nuR (hsum : Summable p) : Measurable (nuR p) :=
  (nuR_monotone hsum).measurable

open MeasureTheory Topology in
open scoped ENNReal in
/-- **The dyadic level of a weight**: a weight in `(0, 1]` lies between `(1/2)^k` and twice that,
for some `k`. -/
theorem exists_dyadic_level {x : ℝ} (hx0 : (0 : ℝ) < x) (hx1 : x ≤ (1 : ℝ)) :
    ∃ k, (1 / 2 : ℝ) ^ k ≤ x ∧ x ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  classical
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | j
  · simp only [pow_zero, mul_one]
    linarith
  · have hj : ¬ (1 / 2 : ℝ) ^ j ≤ x := Nat.find_min hex (by omega)
    rw [pow_succ]
    linarith [not_le.1 hj]

end ProbabilityTheory.Occupancy
