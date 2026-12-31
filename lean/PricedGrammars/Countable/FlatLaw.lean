/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Classical.Combinatorics.BoltzmannMeanMonotone
import PricedGrammars.Countable.Finishing

/-!
# The counting series, its singular point and the flat law on a countable skeleton

For `x ∈ [0, ∞]` the *counting series* from a rule `R` is `𝒞_R(x) = Σ_τ x^{|τ|}` over the finite
derivations from `R`, `|τ|` the number of nodes: the tree total of the table giving every production
the value `x`. Its *singular point* from `s` is `x_G = sup{x : 𝒞_s(x) < ∞}`; its termwise derivative
is `𝒞′_R(x) = Σ_τ |τ|·x^{|τ|−1}`. Where `𝒞` is finite and positive at every rule, the *flat law*
`ℙ_x` is the named law of the constant table `x`: every derivation from `R` has mass
`x^{|τ|}/𝒞_R(x)`, so all derivations of one size are equally likely, and its expected size from `R`
is `n̄_R(x) = x·𝒞′_R(x)/𝒞_R(x)`. This module defines these objects on every countable skeleton and
proves what the flat law needs on countable skeletons: the counting series is the generating
function of the derivation counts by size, finiteness from the start passes along the reach, the
mean size is nondecreasing up to and including the singular point, and, on a productive skeleton
preconditioned at the start, for `x ≠ 0` with the counting series finite at every rule and its
derivative finite at the start, the flat law is safe and is the pricing output at the unit charge of
exactly one exact profile (the last by `CountableSkeleton.existsUnique_isExactProfile_chart_eq`).

## Main definitions

* `CountableSkeleton.countingSeries` — `𝒞_R(x)`, the tree total of the constant table `x`.
* `CountableSkeleton.countingSeriesDeriv` — `𝒞′_R(x) = Σ_τ |τ|·x^{|τ|−1}`.
* `CountableSkeleton.exactCount` — `|Der_n(R)|`, the number of derivations of size `n`, in
  `[0, ∞]`.
* `CountableSkeleton.flatSingularPoint` — `x_G = sup{x : 𝒞_s(x) < ∞}`, in `[0, ∞]`.
* `CountableSkeleton.flatMeanSize` — `n̄_R(x) = x·𝒞′_R(x)/𝒞_R(x)`.
* `CountableSkeleton.flatLaw` — `ℙ_x`, the named law of the constant table `x`.
* `CountableSkeleton.childrenEquivOfMultEqSingle` — at a production with one reference, to `a`,
  its families of children are the derivations from `a`.
* `CountableSkeleton.equalShares` — where every rule has finitely many productions, the share
  `1/n_R` at every production; at the unit charge it prices the unit base.

## Main results

* `CountableSkeleton.countingSeries_eq_tsum`, `CountableSkeleton.countingSeries_eq_tsum_exactCount`
  — `𝒞_R(x) = Σ_τ x^{|τ|} = Σ_n |Der_n(R)|·x^n`; no hypothesis.
* `CountableSkeleton.mul_countingSeriesDeriv_eq_tsum_exactCount` —
  `x·𝒞′_R(x) = Σ_n n·|Der_n(R)|·x^n`; no hypothesis.
* `CountableSkeleton.exactCount_eq_tsum_node`,
  `CountableSkeleton.nodeCount_node_of_mult_eq_single` — derivation counts by the root production;
  a derivation through a one-reference production has one node more than its child.
* `CountableSkeleton.countingSeries_ne_top_of_lt_flatSingularPoint`,
  `CountableSkeleton.countingSeries_eq_top_of_flatSingularPoint_lt` — the counting series from
  `s` is finite below the singular point and infinite above it; no hypothesis.
* `CountableSkeleton.countingSeries_ne_zero` — positive at a productive rule for `x ≠ 0`.
* `CountableSkeleton.countingSeries_ne_top_of_reach` — on a productive skeleton, for `x ≠ 0`,
  finiteness at `s` passes to every rule reachable from `s`.
* `CountableSkeleton.flatMeanSize_le_of_le` — `n̄_R(x) ≤ n̄_R(y)` for `x ≤ y`, when `𝒞_R(x) ≠ 0`
  and `𝒞_R(y) ≠ ∞` (the endpoint `y = x_G` included).
* `CountableSkeleton.derivMass_flatLaw`, `CountableSkeleton.expectedSize_flatLaw` — the flat law
  gives `τ` the mass `x^{|τ|}/𝒞_R(x)` and has expected size `n̄_R(x)`, where `𝒞` is finite and
  positive at every rule.
* `CountableSkeleton.isSafeLaw_flatLaw` — on a productive skeleton preconditioned at `s`, for
  `x ≠ 0` with `𝒞′_s(x)` finite, the flat law (where it is formed) is safe.
* `CountableSkeleton.expectedSize_eq_top_of_refs` — for a strictly positive law, infinite expected
  size at a referenced rule passes to the referencing rule.
* `CountableSkeleton.isShareProfile_equalShares` — equal shares where every rule has finitely many
  productions are a share profile.

## Modeling decisions

* **One formula, no second definition.** `countingSeries x` is
  `CountableSkeleton.extinctionVector` of the constant table `fun _ _ => x` (the tree total of
  `PricedGrammars.Countable.NamedLaw`), and `flatLaw` is `CountableSkeleton.namedLaw` of that
  table; the flat law is read, never installed.
* **Values in `[0, ∞]`.** Every series is a `tsum` in `ℝ≥0∞`; `𝒞_R(x) = ∞` is an honest value, so
  the singular point `x_G = ⨆ {x | 𝒞_s(x) ≠ ∞}` needs no hypothesis and is `0` when the series
  diverges at every positive `x`. The mean size `x·𝒞′/𝒞` reads `ℝ≥0∞` division (junk value `0` where
  `𝒞 = ∞`).
* **Size is the number of nodes** (`CountableSkeleton.Derivation.nodeCount`), at least one, so
  `x·𝒞′_R(x) = Σ_τ |τ|·x^{|τ|}` with no exceptional term.
* **The flat law carries its hypotheses.** `flatLaw x h0 htop` needs `𝒞` positive and finite at
  every rule, as `namedLaw` does; `countingSeries_ne_zero` and `countingSeries_ne_top_of_reach`
  supply them on a productive skeleton preconditioned at the start, for `x ≠ 0` with `𝒞_s(x)`
  finite.
* **The finite instance.** On a finite skeleton the counting series is the size transform of the
  unit rows of `PricedGrammars.DerivationLaw.Census.SizeTilt`; that identification through
  `Skeleton.toCountableSkeleton` is not proved here.

## Scope

* Nothing here proves that `x_G > 0`: at a productive preconditioned skeleton with unboundedly many
  productions per rule it can be `0`
  (`PricedGrammars.CountableSkeleton.FactorialProductionsWitness`).
* The mean size is proved nondecreasing, not strictly increasing, and its derivative is not
  computed; `countingSeriesDeriv` is the termwise series, not proved to be a derivative.
* The parameter rule (the choice of `x` against the unit base's expected size) is not defined;
  equal shares, and so the unit base, are defined only where every rule has finitely many
  productions (a rule with infinitely many productions has no profile with all shares equal).

## Tags

countable skeleton, counting series, singular point, flat law, Boltzmann law, derivation count,
expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### Definitions -/

/-- **The counting series** `𝒞_R(x) = Σ_τ x^{|τ|}` over the finite derivations from `R`: the
tree total of the table giving every production the value `x`
(`countingSeries_eq_tsum`). -/
def countingSeries (x : ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  G.extinctionVector (fun _ _ => x) R

/-- **The derivative series** `𝒞′_R(x) = Σ_τ |τ|·x^{|τ|−1}` of the counting series, term by
term. -/
def countingSeriesDeriv (x : ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, (τ.nodeCount : ℝ≥0∞) * x ^ (τ.nodeCount - 1)

/-- **The number of derivations of size `n`** from `R`, `|Der_n(R)|`, in `[0, ∞]` (infinite when
infinitely many derivations have `n` nodes). -/
def exactCount (R : V) (n : ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if τ.nodeCount = n then 1 else 0

/-- **The singular point** `x_G = sup{x : 𝒞_s(x) < ∞}` of the counting series from `s`. -/
def flatSingularPoint (s : V) : ℝ≥0∞ :=
  ⨆ (x : ℝ≥0∞) (_ : G.countingSeries x s ≠ ⊤), x

/-- **The mean size of the flat law** `n̄_R(x) = x·𝒞′_R(x)/𝒞_R(x)` from `R`. It is `0` where
`𝒞_R(x)` is `0` or `∞`. -/
def flatMeanSize (x : ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  x * G.countingSeriesDeriv x R / G.countingSeries x R

/-- **The flat law** `ℙ_x`: the named law of the table giving every production the value `x`,
where the counting series is positive and finite at every rule. Every derivation from `R` has the
mass `x^{|τ|}/𝒞_R(x)` (`derivMass_flatLaw`). -/
def flatLaw (x : ℝ≥0∞) (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) : G.ProperLaw :=
  G.namedLaw (fun _ _ => x) h0 htop

variable {G}

/-! ### The counting series as a series over derivations and over sizes -/

/-- Under the constant table `x` a derivation has the mass `x^{|τ|}`. -/
theorem derivMass_const (x : ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    G.derivMass (fun _ _ => x) τ = x ^ τ.nodeCount := by
  induction τ with
  | node p ch ih =>
    simp only [derivMass_node, Derivation.nodeCount_node, ih, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_one]

/-- **The counting series is the series** `Σ_τ x^{|τ|}` over the finite derivations. -/
theorem countingSeries_eq_tsum (x : ℝ≥0∞) (R : V) :
    G.countingSeries x R = ∑' τ : G.Derivation R, x ^ τ.nodeCount := by
  rw [countingSeries, ← tsum_derivMass]
  exact tsum_congr fun τ => derivMass_const x τ

/-- A series over the derivations of a function of their size is the series over sizes weighted
by the derivation counts. -/
theorem tsum_nodeCount_eq_tsum_exactCount (f : ℕ → ℝ≥0∞) (R : V) :
    ∑' τ : G.Derivation R, f τ.nodeCount = ∑' n, G.exactCount R n * f n := by
  simp only [exactCount, ← ENNReal.tsum_mul_right, ite_mul, one_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single τ.nodeCount fun n hn => if_neg (Ne.symm hn), if_pos rfl]

/-- **The counting series is the generating function of the derivation counts**:
`𝒞_R(x) = Σ_n |Der_n(R)|·x^n`. -/
theorem countingSeries_eq_tsum_exactCount (x : ℝ≥0∞) (R : V) :
    G.countingSeries x R = ∑' n, G.exactCount R n * x ^ n := by
  rw [countingSeries_eq_tsum, tsum_nodeCount_eq_tsum_exactCount (fun n => x ^ n)]

/-- `x·𝒞′_R(x)` is the size-weighted series `Σ_τ |τ|·x^{|τ|}`. -/
theorem mul_countingSeriesDeriv (x : ℝ≥0∞) (R : V) :
    x * G.countingSeriesDeriv x R =
      ∑' τ : G.Derivation R, (τ.nodeCount : ℝ≥0∞) * x ^ τ.nodeCount := by
  rw [countingSeriesDeriv, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' τ.one_le_nodeCount
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

/-- **The size-weighted counting series by sizes**: `x·𝒞′_R(x) = Σ_n n·|Der_n(R)|·x^n`. -/
theorem mul_countingSeriesDeriv_eq_tsum_exactCount (x : ℝ≥0∞) (R : V) :
    x * G.countingSeriesDeriv x R = ∑' n : ℕ, (n : ℝ≥0∞) * G.exactCount R n * x ^ n := by
  rw [mul_countingSeriesDeriv, tsum_nodeCount_eq_tsum_exactCount (fun n => (n : ℝ≥0∞) * x ^ n)]
  exact tsum_congr fun n => by ring

/-- The derivation count by the root production: `|Der_m(R)|` is the number of pairs of a
production `p` and a child family whose derivation `node p ch` has `m` nodes. -/
theorem exactCount_eq_tsum_node (R : V) (m : ℕ) :
    G.exactCount R m = ∑' p : G.Production R, ∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
      if (Derivation.node p ch).nodeCount = m then 1 else 0 := by
  rw [exactCount, ← (G.derivationEquiv R).symm.tsum_eq, ENNReal.tsum_sigma']
  rfl

/-- At a one-reference production with `c_p = 𝟙_a`, no reference is to a rule other than `a`. -/
theorem mult_eq_zero_of_mult_eq_single {R a S : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single a 1) (h : a ≠ S) : G.mult R p S = 0 := by
  classical
  rw [hp, Finsupp.single_apply, if_neg h]

/-- At a one-reference production with `c_p = 𝟙_a`, there is one reference to the rule `a`. -/
theorem mult_eq_one_of_mult_eq_single {R a : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single a 1) : G.mult R p a = 1 := by
  rw [hp, Finsupp.single_eq_same]

/-- At a one-reference production every reference to `a` is the first. -/
theorem eq_zero_of_mult_eq_single {R a : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single a 1) (i : Fin (G.mult R p a)) : (i : ℕ) = 0 := by
  have := (Fin.cast (mult_eq_one_of_mult_eq_single hp) i).isLt
  rw [Fin.val_cast] at this
  omega

open Classical in
/-- **The child families of a one-reference production** are the derivations of the referenced
rule: when `c_p = 𝟙_a`, a family of children of `p` is one derivation from `a`. -/
def childrenEquivOfMultEqSingle {R a : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1) :
    (∀ S, Fin (G.mult R p S) → G.Derivation S) ≃ G.Derivation a where
  toFun ch := ch a ⟨0, by rw [mult_eq_one_of_mult_eq_single hp]; exact Nat.one_pos⟩
  invFun t S i := if h : a = S then h ▸ t else
    (Fin.cast (mult_eq_zero_of_mult_eq_single hp h) i).elim0
  left_inv ch := by
    funext S i
    by_cases h : a = S
    · subst h
      dsimp only
      rw [dif_pos rfl]
      exact congrArg (ch a) (Fin.ext (eq_zero_of_mult_eq_single hp i).symm)
    · exact (Fin.cast (mult_eq_zero_of_mult_eq_single hp h) i).elim0
  right_inv t := by simp

/-- A derivation through a one-reference production has one node more than its child. -/
theorem nodeCount_node_of_mult_eq_single {R a : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeCount = 1 + (G.childrenEquivOfMultEqSingle p hp ch).nodeCount := by
  have ha : a ∈ (G.mult R p).support := by rw [hp]; simp
  rw [Derivation.nodeCount_node, Finset.sum_eq_single_of_mem a ha]
  · congr 1
    exact Fintype.sum_eq_single _ fun i hi =>
      absurd (Fin.ext (eq_zero_of_mult_eq_single hp i)) hi
  · intro S _ hS
    exact Finset.sum_eq_zero fun i _ =>
      (Fin.cast (mult_eq_zero_of_mult_eq_single hp (Ne.symm hS)) i).elim0

/-- The mean size is the ratio of the size-weighted series to the counting series. -/
theorem flatMeanSize_eq (x : ℝ≥0∞) (R : V) :
    G.flatMeanSize x R = (∑' τ : G.Derivation R, (τ.nodeCount : ℝ≥0∞) * x ^ τ.nodeCount) /
      ∑' τ : G.Derivation R, x ^ τ.nodeCount := by
  rw [flatMeanSize, mul_countingSeriesDeriv, countingSeries_eq_tsum]

/-! ### Monotonicity and the singular point -/

/-- The counting series is monotone in `x`. -/
theorem countingSeries_mono {x y : ℝ≥0∞} (hxy : x ≤ y) (R : V) :
    G.countingSeries x R ≤ G.countingSeries y R := by
  rw [countingSeries_eq_tsum, countingSeries_eq_tsum]
  exact ENNReal.tsum_le_tsum fun τ => pow_le_pow_left' hxy _

/-- **Above the singular point the counting series from `s` is infinite.** -/
theorem countingSeries_eq_top_of_flatSingularPoint_lt {s : V} {x : ℝ≥0∞}
    (hx : G.flatSingularPoint s < x) : G.countingSeries x s = ⊤ := by
  by_contra h
  exact (le_biSup (fun y => y) h).not_gt hx

/-- **Below the singular point the counting series from `s` is finite.** -/
theorem countingSeries_ne_top_of_lt_flatSingularPoint {s : V} {x : ℝ≥0∞}
    (hx : x < G.flatSingularPoint s) : G.countingSeries x s ≠ ⊤ := by
  obtain ⟨y, hy, hxy⟩ := lt_biSup_iff.mp hx
  exact ne_top_of_le_ne_top hy (countingSeries_mono hxy.le s)

/-- A value at which the counting series from `s` is finite lies below the singular point. -/
theorem le_flatSingularPoint {s : V} {x : ℝ≥0∞} (hx : G.countingSeries x s ≠ ⊤) :
    x ≤ G.flatSingularPoint s :=
  le_biSup (fun y => y) hx

/-- **The mean size is nondecreasing up to and including the singular point**: for `x ≤ y` with
`𝒞_R(x) ≠ 0` and `𝒞_R(y) ≠ ∞`, `n̄_R(x) ≤ n̄_R(y)`. -/
theorem flatMeanSize_le_of_le {x y : ℝ≥0∞} (hxy : x ≤ y) {R : V}
    (h0 : G.countingSeries x R ≠ 0) (htop : G.countingSeries y R ≠ ⊤) :
    G.flatMeanSize x R ≤ G.flatMeanSize y R := by
  rw [countingSeries_eq_tsum] at h0 htop
  rw [flatMeanSize_eq, flatMeanSize_eq]
  have h := Boltzmann.tsum_size_mul_pow_div_le (fun _ : G.Derivation R => (1 : ℝ≥0∞))
    (fun τ => τ.nodeCount) hxy (by simpa using h0) (by simpa using htop)
  simpa using h

/-! ### Positivity and finiteness along the reach -/

/-- **The counting series is positive at a productive rule** for `x ≠ 0`. -/
theorem countingSeries_ne_zero {R : V} (hR : G.IsProductive R) {x : ℝ≥0∞} (hx : x ≠ 0) :
    G.countingSeries x R ≠ 0 := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hR
  rw [countingSeries_eq_tsum]
  exact (pos_iff_ne_zero.2 (pow_ne_zero _ hx)).trans_le (ENNReal.le_tsum τ) |>.ne'

/-- At `x = 0` the counting series vanishes: every derivation has a node. -/
theorem countingSeries_zero (R : V) : G.countingSeries 0 R = 0 := by
  rw [countingSeries_eq_tsum]
  exact ENNReal.tsum_eq_zero.2 fun τ => zero_pow (Nat.one_le_iff_ne_zero.mp τ.one_le_nodeCount)

/-- At `x = ∞` the counting series is infinite at a productive rule. -/
theorem countingSeries_top {R : V} (hR : G.IsProductive R) : G.countingSeries ⊤ R = ⊤ := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hR
  rw [countingSeries_eq_tsum]
  have h := ENNReal.top_pow (Nat.one_le_iff_ne_zero.mp τ.one_le_nodeCount)
  exact top_unique (h.symm.le.trans (ENNReal.le_tsum τ))

/-- On a productive skeleton, for `x ≠ 0`, a rule that references a rule of infinite counting
series has infinite counting series. -/
theorem countingSeries_eq_top_of_refs (hG : G.Productive) {x : ℝ≥0∞} (hx : x ≠ 0) {R S : V}
    (h : G.Refs R S) (hS : G.countingSeries x S = ⊤) : G.countingSeries x R = ⊤ := by
  classical
  obtain ⟨p, hp⟩ := h
  have hS' : G.extinctionVector (fun _ _ => x) S = ⊤ := hS
  have hfix := congrFun (G.generatingMap_extinctionVector (fun _ _ => x)) R
  rw [generatingMap_apply] at hfix
  change _ = G.countingSeries x R at hfix
  rw [← hfix]
  refine top_unique (le_trans ?_ (ENNReal.le_tsum p))
  have hmem : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hp
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
  rw [hS', ENNReal.top_pow hp, ENNReal.top_mul, ENNReal.mul_top hx]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => pow_ne_zero _ (countingSeries_ne_zero (hG T) hx)

/-- **Finiteness passes along the reach**: on a productive skeleton, for `x ≠ 0`, if the counting
series from `s` is finite then so is the counting series from every rule reachable from `s`. -/
theorem countingSeries_ne_top_of_reach (hG : G.Productive) {x : ℝ≥0∞} (hx : x ≠ 0) {s R : V}
    (h : G.Reach s R) (hs : G.countingSeries x s ≠ ⊤) : G.countingSeries x R ≠ ⊤ := by
  induction h with
  | refl => exact hs
  | tail _ hrefs ih => exact fun hT => ih (countingSeries_eq_top_of_refs hG hx hrefs hT)

/-! ### The flat law -/

/-- **The flat law gives every derivation of a size the same mass**: `ℙ_x(τ) = x^{|τ|}/𝒞_R(x)`. -/
theorem derivMass_flatLaw {x : ℝ≥0∞} (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.flatLaw x h0 htop).rows τ = x ^ τ.nodeCount / G.countingSeries x R := by
  change G.derivMass (G.extinctionDualRows fun _ _ => x) τ = _
  rw [derivMass_extinctionDualRows _ h0 htop, derivMass_const]
  rfl

/-- The flat law finishes from every rule. -/
theorem isFinishing_flatLaw {x : ℝ≥0∞} (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) : G.IsFinishing (G.flatLaw x h0 htop).rows :=
  isFinishing_extinctionDualRows _ h0 htop

/-- **The expected size of the flat law** from `R` is `n̄_R(x) = x·𝒞′_R(x)/𝒞_R(x)`. -/
theorem expectedSize_flatLaw {x : ℝ≥0∞} (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) (R : V) :
    G.expectedSize (G.flatLaw x h0 htop).rows R = G.flatMeanSize x R := by
  rw [← tsum_derivMass_mul_nodeCount_eq _ (congrFun (isFinishing_flatLaw h0 htop) R),
    flatMeanSize, mul_countingSeriesDeriv]
  simp_rw [derivMass_flatLaw h0 htop, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun τ => by ring

/-- The flat law of a nonzero value is strictly positive. -/
theorem isPositiveLaw_flatLaw {x : ℝ≥0∞} (hx : x ≠ 0) (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) : IsPositiveLaw (G.flatLaw x h0 htop) :=
  isPositiveLaw_namedLaw _ h0 htop fun _ _ => hx

/-- For a strictly positive law, infinite expected size at a referenced rule gives infinite
expected size at the referencing rule. -/
theorem expectedSize_eq_top_of_refs {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R S : V}
    (h : G.Refs R S) (hS : G.expectedSize Q.rows S = ⊤) : G.expectedSize Q.rows R = ⊤ := by
  have hM := (meanMatrix_ne_zero_iff_refs hQ R S).mpr h
  have hfix := congrFun ((G.meanMatrix Q.rows).potential_eq 1) R
  rw [expectedSize, hfix, Pi.add_apply]
  refine top_unique (le_trans ?_ le_add_self)
  rw [NonnegKernel.smul_apply]
  refine le_trans ?_ (ENNReal.le_tsum S)
  rw [← expectedSize, hS, ENNReal.mul_top hM]

/-- **The flat law is safe where the counting series and its derivative are finite at the
start**: on a productive skeleton preconditioned at `s`, for `x ≠ 0` with `𝒞′_s(x)` finite, the
flat law at `x` is strictly positive and of finite expected size from every rule. -/
theorem isSafeLaw_flatLaw (hG : G.Productive) {s : V} (hs : G.IsPreconditioned s) {x : ℝ≥0∞}
    (hx : x ≠ 0) (hd : G.countingSeriesDeriv x s ≠ ⊤) (h0 : ∀ R, G.countingSeries x R ≠ 0)
    (htop : ∀ R, G.countingSeries x R ≠ ⊤) : G.IsSafeLaw (G.flatLaw x h0 htop) := by
  have hpos := isPositiveLaw_flatLaw hx h0 htop
  refine ⟨hpos, fun R => ?_⟩
  have hxtop : x ≠ ⊤ := by
    rintro rfl
    exact htop s (countingSeries_top (hG s))
  have hS : G.expectedSize (G.flatLaw x h0 htop).rows s ≠ ⊤ := by
    rw [expectedSize_flatLaw]
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top hxtop hd) (h0 s)
  induction hs R with
  | refl => exact hS
  | tail _ hrefs ih => exact fun hT => ih (expectedSize_eq_top_of_refs hpos hrefs hT)

/-! ### Equal shares and safe laws at the unit charge -/

variable (G) in
/-- **Equal shares** on a skeleton with finitely many productions at every rule: every production of
`R` gets the share `1/n_R`, `n_R` the number of productions of `R`. At the unit charge they price
the unit base. -/
def equalShares [∀ R, Fintype (G.Production R)] : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R _ => (Fintype.card (G.Production R) : ℝ≥0∞)⁻¹

/-- Equal shares where every rule has finitely many productions form a share profile. -/
theorem isShareProfile_equalShares [∀ R, Fintype (G.Production R)] :
    G.IsShareProfile G.equalShares := by
  have hc : ∀ R, (Fintype.card (G.Production R) : ℝ≥0∞) ≠ 0 := fun R =>
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun R p => ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
    ENNReal.inv_ne_top.mpr (hc R)⟩, fun R => ?_⟩
  rw [shareScale_apply, tsum_fintype]
  simp only [equalShares]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (hc R) (ENNReal.natCast_ne_top _)

end CountableSkeleton

end PricedGrammars

end
