/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Order.FixedPointSemiconj
import PricedGrammars.Countable.Finishing

/-!
# Walk grammars on the integers, and laws whose numbers of references do not depend on the rule

A *walk grammar* (coined) has rules `R_n`, `n : ℤ`, and every production of `R_n` references
rules at shifts of `n`: at level `n` a countable nonempty type `P n` of productions, and at each
production `p` a finitely supported shift multiset `c n p : ℤ →₀ ℕ`, the production referencing
`R_{n+j}` exactly `c n p j` times. `CountableSkeleton.walk P c` is the countable skeleton. The
mean matrix of a row function then moves from `R_n` to `R_{n+j}` with the mean
`Σ_p Q(p|R_n)·c n p j`, and on a nearest-neighbour walk (shifts `±1` only) the harmonic vectors
solve a two-term recurrence.

A second section reads any countable skeleton through a law whose distribution of the number of
references is the same at every rule ("lumpable with one class"): the mean matrix maps constants to
constants, so the expected charge at a constant charge per node, the expected size and the `ℓ∞`
spectral radius are those of one rule, and the finishing probabilities are the constant least fixed
point of the one-rule generating function.

## Main definitions

* `CountableSkeleton.walk` — the walk skeleton of per-level production types and shift multisets.
* `CountableSkeleton.walkMean` — the mean number `Σ_p Q(p|R_n)·c n p j` of references at shift `j`.

## Main results

* `CountableSkeleton.walk_prodCharge`, `CountableSkeleton.walk_chargedPhiAtShares_apply` — the
  production charge and the charged operator read through the shifts.
* `CountableSkeleton.walk_meanMatrix_apply_add`, `CountableSkeleton.walk_meanMatrix_smul_apply` —
  the mean matrix's entry from `R_n` to `R_{n+j}` is `walkMean n j`, and its action is
  `Σ_j walkMean n j·h(n+j)`.
* `CountableSkeleton.walk_meanMatrix_smul_apply_of_nearest`,
  `CountableSkeleton.walk_isHarmonic_iff_of_nearest` — on a nearest-neighbour walk,
  `(M h)(n) = walkMean n 1·h(n+1) + walkMean n (−1)·h(n−1)`, and the harmonic vectors are the
  solutions of that two-term recurrence.
* `CountableSkeleton.meanMatrix_pow_smul_const`,
  `CountableSkeleton.expectedCharge_eq_of_tsum_mul_refCount_eq`,
  `CountableSkeleton.expectedSize_eq_of_tsum_mul_refCount_eq`,
  `CountableSkeleton.linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq` — on any countable
  skeleton, if the mean number of references `Σ_p Q(p|R)·|p|` is `r` at every rule: `M^j 𝟙 = r^j`,
  the expected charge at a charge per node constant `d` is `d/(1 − r)`, the expected size is `1/(1 −
  r)`, and `ρ_∞(M_Q) = r`.
* `CountableSkeleton.generatingMap_const_apply`,
  `CountableSkeleton.extinctionVector_eq_const_lfp` — on any countable skeleton the tree system
  at a constant `s` is `Σ_p Q(p|R)·s^{|p|}`; if that is one function `f(s)` at every rule, the
  tree total is the constant least fixed point of `f`.

## Modeling decisions

* **Shifts, not targets.** A production of `R_n` is given by its shift multiset; the reference
  multiset is the shift multiset moved to `n` (`Finsupp.equivMapDomain` along `j ↦ n + j`), so every
  level may have its own productions and shifts.
* **Lumping is a hypothesis on the law, not a construction.** The one-class statements hold on
  every countable skeleton; their hypothesis says that the statistics of the law's number of
  references are the same at every rule. No quotient grammar is built.

## Scope

The walk grammar lives on `ℤ`; a walk on `ℕ` with boundary levels (a one-counter pattern) is not
of this form and is not covered here. No transience or recurrence criterion, no local rate and no
Green function of a walk is proved; harmonic vectors are characterised by their recurrence only,
and no explicit solution is computed. The one-class statements need the same mean number of
references, or the same generating function of the number of references, at every rule.

## Tags

countable skeleton, walk grammar, one-counter, branching random walk, harmonic function,
two-term recurrence, lumpable, tree total
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The walk skeleton -/

/-- **The walk skeleton** of per-level data: rules `R_n`, `n : ℤ`; the productions of `R_n` are
`P n`, and a production `p` of `R_n` references `R_{n+j}` exactly `c n p j` times. -/
abbrev walk (P : ℤ → Type*) [∀ n, Countable (P n)] [∀ n, Nonempty (P n)]
    (c : ∀ n, P n → ℤ →₀ ℕ) : CountableSkeleton ℤ where
  Production := P
  countable := inferInstance
  nonempty := inferInstance
  mult n p := Finsupp.equivMapDomain (Equiv.addLeft n) (c n p)

variable {P : ℤ → Type*} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] (c : ∀ n, P n → ℤ →₀ ℕ)

/-- **The mean number of references at shift `j`** from `R_n` of a row function `Q` on the walk with
shift multisets `c`: `Σ_p Q(p|R_n)·c n p j`. -/
def walkMean (Q : ∀ n, P n → ℝ≥0∞) (n j : ℤ) : ℝ≥0∞ := ∑' p, Q n p * c n p j

variable {c}

/-- The references of a production of `R_n` at `R_{n+j}` is its multiplicity at shift `j`. -/
theorem walk_mult_apply_add (n : ℤ) (p : P n) (j : ℤ) : (walk P c).mult n p (n + j) = c n p j := by
  simp [Finsupp.equivMapDomain_apply]

/-- The references of a production of `R_n` at `S` is its multiplicity at shift `S − n`. -/
theorem walk_mult_apply (n : ℤ) (p : P n) (S : ℤ) : (walk P c).mult n p S = c n p (S - n) := by
  simp [Finsupp.equivMapDomain_apply, neg_add_eq_sub]

/-- **The production charge of a production `p` of `R_n` on the walk with shift multisets `c`, at a
state `x`**: `γ(p) + Σ_j c n p j·x(n+j)`. -/
theorem walk_prodCharge (γ : ∀ n, P n → ℝ≥0) (x : ℤ → ℝ≥0∞) {n : ℤ} (p : P n) :
    (walk P c).prodCharge γ x p = γ n p + ∑' j, (c n p j : ℝ≥0∞) * x (n + j) := by
  rw [prodCharge_eq_tsum, ← (Equiv.addLeft n).tsum_eq]
  simp [Finsupp.equivMapDomain_apply]

/-- **The charged operator of the walk with shift multisets `c`**:
`Φ_m(x)(n) = (Σ_p m_p/(γ(p) + Σ_j c n p j·x(n+j)))⁻¹`. -/
theorem walk_chargedPhiAtShares_apply (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)
    (x : ℤ → ℝ≥0∞) (n : ℤ) :
    (walk P c).chargedPhiAtShares γ m x n =
      (∑' p, m n p / (γ n p + ∑' j, (c n p j : ℝ≥0∞) * x (n + j)))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  simp only [walk_prodCharge]

/-! ### The mean matrix of a walk -/

/-- The entry of the mean matrix from `R_n` to `R_{n+j}` is the mean at shift `j`. -/
theorem walk_meanMatrix_apply_add (Q : ∀ n, P n → ℝ≥0∞) (n j : ℤ) :
    (walk P c).meanMatrix Q n (n + j) = walkMean c Q n j := by
  simp [meanMatrix_apply, Finsupp.equivMapDomain_apply, walkMean]

/-- **The mean matrix of a walk acting on a vector**: `(M h)(n) = Σ_j walkMean n j·h(n+j)`. -/
theorem walk_meanMatrix_smul_apply (Q : ∀ n, P n → ℝ≥0∞) (h : ℤ → ℝ≥0∞) (n : ℤ) :
    ((walk P c).meanMatrix Q • h) n = ∑' j, walkMean c Q n j * h (n + j) := by
  rw [NonnegKernel.smul_apply, ← (Equiv.addLeft n).tsum_eq]
  simp only [Equiv.coe_addLeft, walk_meanMatrix_apply_add]

/-- A level of a walk is **nearest-neighbour** when every production references only the
neighbouring levels. -/
def IsNearestLevel (c : ∀ n, P n → ℤ →₀ ℕ) (n : ℤ) : Prop :=
  ∀ (p : P n) (j : ℤ), c n p j ≠ 0 → j = 1 ∨ j = -1

omit [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] in
/-- At a nearest-neighbour level the mean at every shift other than `±1` vanishes. -/
theorem walkMean_eq_zero_of_isNearestLevel {n : ℤ} (hn : IsNearestLevel c n)
    (Q : ∀ n, P n → ℝ≥0∞) {j : ℤ} (hj : j ≠ 1 ∧ j ≠ -1) : walkMean c Q n j = 0 := by
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  by_cases hp : c n p j = 0
  · simp [hp]
  · exact absurd (hn p j hp) (by tauto)

/-- **The mean matrix at a nearest-neighbour level**:
`(M h)(n) = walkMean n 1·h(n+1) + walkMean n (−1)·h(n−1)`. -/
theorem walk_meanMatrix_smul_apply_of_nearest {n : ℤ} (hn : IsNearestLevel c n)
    (Q : ∀ n, P n → ℝ≥0∞) (h : ℤ → ℝ≥0∞) :
    ((walk P c).meanMatrix Q • h) n =
      walkMean c Q n 1 * h (n + 1) + walkMean c Q n (-1) * h (n - 1) := by
  rw [walk_meanMatrix_smul_apply, tsum_eq_sum (s := {1, -1}) fun j hj => by
    rw [walkMean_eq_zero_of_isNearestLevel hn Q (by simpa [not_or] using hj), zero_mul],
    sum_pair (by decide), sub_eq_add_neg]

/-- **The harmonic vectors of a nearest-neighbour walk** solve the two-term recurrence
`walkMean n 1·h(n+1) + walkMean n (−1)·h(n−1) = h(n)` at every level. -/
theorem walk_isHarmonic_iff_of_nearest (hc : ∀ n, IsNearestLevel c n) (Q : ∀ n, P n → ℝ≥0∞)
    (h : ℤ → ℝ≥0∞) :
    ((walk P c).meanMatrix Q).IsHarmonic h ↔
      ∀ n, walkMean c Q n 1 * h (n + 1) + walkMean c Q n (-1) * h (n - 1) = h n := by
  simp only [NonnegKernel.IsHarmonic, funext_iff, walk_meanMatrix_smul_apply_of_nearest (hc _)]

/-! ### Laws with one distribution of the number of references at every rule -/

section Lumping

variable {V : Type*} {G : CountableSkeleton V}

/-- **The mean matrix acting on a constant** `c` is the mean number of references times `c`:
`(M_Q c)(R) = (Σ_p Q(p|R)·|p|)·c`. -/
theorem meanMatrix_smul_const_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (a : ℝ≥0∞) (R : V) :
    (G.meanMatrix Q • fun _ => a) R = (∑' p, Q R p * G.refCount p) * a := by
  rw [meanMatrix_smul_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [mul_assoc, ← sum_mul, refCount, Finsupp.degree_apply, Nat.cast_sum]

/-- **One mean number of references at every rule**: if `Σ_p Q(p|R)·|p| = r` at every rule, the
powers of the mean matrix map a constant `a` to `r^j·a`. -/
theorem meanMatrix_pow_smul_const {Q : ∀ R, G.Production R → ℝ≥0∞} {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q R p * G.refCount p = r) (j : ℕ) (a : ℝ≥0∞) :
    G.meanMatrix Q ^ j • (fun _ : V => a) = fun _ => r ^ j * a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [(NonnegKernel.pow_succ_smul _ j _).2, ih]
    funext R
    rw [meanMatrix_smul_const_apply, hr, pow_succ]
    ring

/-- **The expected charge at one mean number of references and a constant charge per node**: if `Σ_p
Q(p|R)·|p| = r` and `d^γ_Q(R) = d` at every rule, then `Γ̄^γ_Q(R) = d/(1 − r)` (read in `[0,
∞]`). -/
theorem expectedCharge_eq_of_tsum_mul_refCount_eq {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {r d : ℝ≥0∞} (hr : ∀ R, ∑' p, Q R p * G.refCount p = r)
    (hd : ∀ R, G.chargePerNode γ Q R = d) (R : V) :
    G.expectedCharge γ Q R = (1 - r)⁻¹ * d := by
  have hd' : G.chargePerNode γ Q = fun _ => d := funext hd
  rw [expectedCharge, NonnegKernel.potential_apply, hd']
  simp only [meanMatrix_pow_smul_const hr]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- **The expected size at one mean number of references** `r`: `1/(1 − r)` at every rule. -/
theorem expectedSize_eq_of_tsum_mul_refCount_eq {Q : ∀ R, G.Production R → ℝ≥0∞} {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q R p * G.refCount p = r) (R : V) : G.expectedSize Q R = (1 - r)⁻¹ := by
  rw [expectedSize, NonnegKernel.potential_apply]
  have h1 : (1 : V → ℝ≥0∞) = fun _ => 1 := rfl
  simp only [h1, meanMatrix_pow_smul_const hr, mul_one]
  exact ENNReal.tsum_geometric r

/-- **The `ℓ∞` spectral radius of the mean matrix at one mean number of references** `r` is `r`, on
a nonempty rule type. -/
theorem linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq [Nonempty V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} {r : ℝ≥0∞} (hr : ∀ R, ∑' p, Q R p * G.refCount p = r) :
    NonnegKernel.linftySpectralRadius (G.meanMatrix Q) = r := by
  have hnorm : ∀ j, NonnegKernel.linftyNorm (G.meanMatrix Q ^ j) = r ^ j := fun j => by
    have hrow : ∀ R, ∑' S, (G.meanMatrix Q ^ j) R S = r ^ j := fun R => by
      have := congrFun (meanMatrix_pow_smul_const hr j 1) R
      simpa [NonnegKernel.smul_apply] using this
    simp only [NonnegKernel.linftyNorm, hrow, ciSup_const]
  refine NonnegKernel.linftySpectralRadius_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [hnorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity),
    ENNReal.rpow_one]

/-- **The tree system at a constant**: `T_Q(s)(R) = Σ_p Q(p|R)·s^{|p|}`. -/
theorem generatingMap_const_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) :
    G.generatingMap Q (fun _ => s) R = ∑' p, Q R p * s ^ G.refCount p := by
  rw [generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [Finsupp.prod, prod_pow_eq_pow_sum, refCount, Finsupp.degree_apply]

/-- **One generating function at every rule gives a constant tree total**: if the tree
system at every constant `s` is `f(s)` at every rule, for a monotone `f`, then the tree total
is the constant least fixed point of `f`. -/
theorem extinctionVector_eq_const_lfp {Q : ∀ R, G.Production R → ℝ≥0∞} (f : ℝ≥0∞ →o ℝ≥0∞)
    (hf : ∀ R s, G.generatingMap Q (fun _ => s) R = f s) :
    G.extinctionVector Q = fun _ => OrderHom.lfp f :=
  OrderHom.lfp_eq_of_semiconj (l := fun a (_ : V) => a) (u := fun s => ⨅ R, s R)
    (fun _ _ => le_iInf_iff.symm) fun s => funext fun R => hf R s

end Lumping

end CountableSkeleton

end PricedGrammars

end
