/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SizeSemigroupFekete
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.Skeleton.FragmentCut

/-!
# Two holes at one rule, and the growth rate of its strata

The derivations from a rule, graded by size and weighted by a power of their likelihood, have an
exponential growth rate: the upper limit of the normalised logarithms of the graded sums. That the
upper limit is a genuine limit — along the sizes the derivations realise, which is the only place a
graded sum is positive — needs the graded sums to be *supermultiplicative*, and nothing in the
grading alone supplies that.

This file supplies it from one piece of combinatorics. A **rejoining fragment** at a rule is a
partial derivation from that rule carrying *two* distinguished holes at the same rule, with no other
hole. Plugging one complete derivation at each distinguished hole is injective in the pair, adds the
two sizes to the fragment's own number of production nodes, and multiplies the two likelihoods by
the fragment's own factor. So the graded sums satisfy the shifted supermultiplicativity the
size-semigroup Fekete engine consumes, with the fragment's number of production nodes as the shift
and its own factor as the connecting factor.

Running the engine identifies the Fekete limit with the growth rate: it is at most the slope of
every affine upper bound on the logarithms of the graded sums, and the growth rate is at most the
Fekete limit because the graded sums vanish off the realised sizes. The conclusion is the two-sided
`o(n)` statement along the realised sizes.

## Main definitions

* `Skeleton.attainableSizes` — the sizes of the complete derivations from a rule.
* `Skeleton.gradedTerm` — the weight a derivation contributes to the graded sum at a size and
  an order.
* `Skeleton.StrataLogRate` — the two-sided `o(n)` statement: along the realised sizes the
  logarithm of the graded sum is within `ε · n` of the growth rate times `n`.
* `Skeleton.Rejoin` — a partial derivation from a rule with two distinguished holes at that rule and
  no other hole; `Skeleton.Rejoin.size` — its number of production nodes; `Skeleton.Rejoin.fillFun`,
  `Skeleton.Rejoin.fill` — plugging a pair of complete derivations into it;
  `Skeleton.Rejoin.connectingFactor` — its own factor read at an order.

## Main results

* `BlockLift.Fragment.eq_of_order_eq_zero_hole`,
  `BlockLift.Fragment.sum_hole_eq_of_eq_zero_pair`,
  `BlockLift.Fragment.prod_hole_eq_of_eq_one_pair` — a fragment with no production node carries at
  most one hole at a rule; a sum, resp. product, over the holes collapses to two named holes
  when every other one is neutral.
* `Skeleton.Rejoin.fill_injective` — **plugging a pair into a rejoining fragment is
  injective**.
* `Skeleton.Rejoin.nodeCount_fill`, `Skeleton.Rejoin.prob_fill` — the size and the
  likelihood of the result.
* `Skeleton.Rejoin.one_le_size` — a rejoining fragment applies at least one production.
* `Skeleton.strataSum_eq_zero_of_not_mem_attainableSizes` — off the realised sizes the graded sum
  vanishes.
* `Skeleton.Rejoin.connectingFactor_mul_strataSum_mul_le` — **the graded sums are
  supermultiplicative up to the fragment's shift and connecting factor**.
* `Skeleton.Rejoin.shiftedSupermul` — the same, in the form the Fekete engine consumes.
* `Skeleton.exists_affine_log_strataSum_le` — an affine upper bound on the logarithms of the
  graded sums above the growth rate.
* `Skeleton.Rejoin.feketeLim_eq` — at strictly positive rows, a nonnegative order, a rule with a
  complete derivation and a finite growth rate, the Fekete limit is the growth rate.
* `Skeleton.strataLogRate_of_rejoin` — **a rejoining fragment gives the two-sided `o(n)` statement
  along the realised sizes**, at strictly positive rows, a nonnegative order, a rule with a complete
  derivation and a finite growth rate.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows are the
  caller's, the only hypothesis on them is strict positivity, and the graded sums are the ones read
  at the caller's order. The connecting factor is a product of row entries already present
  in the fragment, raised to the order; no row is edited and no family of laws is indexed by the
  order.
* **Branching is the mechanism, not an obstruction.** Given a complete derivation at every rule, a
  rejoining fragment exists at every rule of a cyclic component that some production re-enters
  twice (`Skeleton.exists_rejoin_of_entersTwice`, in `DoubleReferenceRejoin`), which is a
  branching phenomenon; the statements here take such a fragment as data and read nothing else
  about the grammar. Nothing reads the period of a dependency graph, which ignores the finished
  branches a size counts.
* **The two holes are at one rule and are distinguished.** Injectivity is of the map on *pairs*, at
  a fixed fragment and a fixed pair of holes; the map that forgets which hole is which, or which
  fragment was used, is not injective and is not used.
* **The order is nonnegative where a power of a product is split.** Splitting the power of a product
  of likelihoods into the product of the powers is the nonnegative-order rule for the extended
  nonnegative reals; the statements that need it carry `0 ≤ β`.
* **Graded sums are read in the extended nonnegative reals and transported to the reals.** The
  Fekete engine runs on real sequences, so the graded sums are read through their real parts, which
  is legitimate exactly because a graded sum is finite at strictly positive rows.
* **The realised sizes, not an arithmetic progression.** The support of the graded sums is the set
  of sizes the derivations realise; no statement here says which sizes those are, and no span,
  residue or greatest common divisor is read.

## Scope

Not proved here: that a rejoining fragment exists at any particular rule — that is the caller's
data; that none exists at a rule whose own component is entered at most once per production is
not stated in the library, and nothing here covers such a rule; anything about completed returns,
spans, occupied residues, or the strata read from another start; that the growth rate is
finite, which is a hypothesis where it is needed; any rate in the `o(n)` statement, and none is
available. No witness grammar is built.

## Tags

derivation fragment, hole, supermultiplicativity, Fekete limit, growth rate
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

open ExpGrowth Filter Fekete

/-! ### Reading the holes of a fragment at two of them -/

namespace BlockLift

namespace Fragment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A fragment with no production node carries at most one hole at a rule**: it is the bare
fragment, whose holes at a rule form a subsingleton. -/
theorem eq_of_order_eq_zero_hole : ∀ {R : V} (β : Fragment G R), β.order = 0 →
    ∀ {S : V} (u v : β.Hole S), u = v
  | _, .hole _, _, _, _, _ => Subtype.ext rfl
  | _, .node _ _, h, _, _, _ => absurd h (by rw [order_node]; omega)

variable [DecidableEq V]

/-- **A sum over the holes collapses** to the values at two distinct named holes at one rule when
every other hole contributes `0`. -/
theorem sum_hole_eq_of_eq_zero_pair {R T : V} (β : Fragment G R) {M : Type*} [AddCommMonoid M]
    (φ : ∀ S, β.Hole S → M) (u v : β.Hole T) (huv : u ≠ v)
    (h : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ →
      (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, v⟩ → φ S s = 0) :
    ∑ S, ∑ s : β.Hole S, φ S s = φ T u + φ T v := by
  rw [Finset.sum_eq_single T (fun S _ hS => ?_) (fun hc => absurd (Finset.mem_univ T) hc)]
  · refine Finset.sum_eq_add_of_mem u v (Finset.mem_univ u) (Finset.mem_univ v) huv ?_
    intro s _ hs
    exact h T s (fun hEq => hs.1 (eq_of_heq (Sigma.mk.inj hEq).2))
      (fun hEq => hs.2 (eq_of_heq (Sigma.mk.inj hEq).2))
  · exact Finset.sum_eq_zero fun s _ => h S s (fun hEq => hS (congrArg Sigma.fst hEq))
      (fun hEq => hS (congrArg Sigma.fst hEq))

/-- **A product over the holes collapses** to the values at two distinct named holes at one rule
when every other hole contributes `1`. -/
theorem prod_hole_eq_of_eq_one_pair {R T : V} (β : Fragment G R) {M : Type*} [CommMonoid M]
    (φ : ∀ S, β.Hole S → M) (u v : β.Hole T) (huv : u ≠ v)
    (h : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ →
      (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, v⟩ → φ S s = 1) :
    ∏ S, ∏ s : β.Hole S, φ S s = φ T u * φ T v := by
  rw [Finset.prod_eq_single T (fun S _ hS => ?_) (fun hc => absurd (Finset.mem_univ T) hc)]
  · refine Finset.prod_eq_mul_of_mem u v (Finset.mem_univ u) (Finset.mem_univ v) huv ?_
    intro s _ hs
    exact h T s (fun hEq => hs.1 (eq_of_heq (Sigma.mk.inj hEq).2))
      (fun hEq => hs.2 (eq_of_heq (Sigma.mk.inj hEq).2))
  · exact Finset.prod_eq_one fun s _ => h S s (fun hEq => hS (congrArg Sigma.fst hEq))
      (fun hEq => hS (congrArg Sigma.fst hEq))

end Fragment

end BlockLift

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The sizes the derivations from a rule realise -/

/-- **The realised sizes** of a rule: the sizes of the complete derivations from it. -/
def attainableSizes (G : Skeleton V) (R : V) : Set ℕ :=
  {n | ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n}

/-- Membership in the realised sizes, unfolded. -/
theorem mem_attainableSizes {R : V} {n : ℕ} :
    n ∈ G.attainableSizes R ↔ ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n := Iff.rfl

/-- **The weight a derivation contributes to a graded sum**: its likelihood to the order at its own
size, and nothing at any other size. -/
noncomputable def gradedTerm (Q : G.ProdFun) {R : V} (n : ℕ) (β : ℝ) (τ : G.Derivation R) :
    ℝ≥0∞ :=
  if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) ^ β else 0

/-- The contribution at the derivation's own size. -/
theorem gradedTerm_of_eq (Q : G.ProdFun) {R : V} {n : ℕ} (β : ℝ) {τ : G.Derivation R}
    (h : DerivationLaw.nodeCount τ = n) :
    gradedTerm Q n β τ = ENNReal.ofReal (τ.prob Q) ^ β := if_pos h

/-- The contribution at any other size. -/
theorem gradedTerm_of_ne (Q : G.ProdFun) {R : V} {n : ℕ} (β : ℝ) {τ : G.Derivation R}
    (h : DerivationLaw.nodeCount τ ≠ n) : gradedTerm Q n β τ = 0 := if_neg h

/-- The graded sum is the sum of the contributions. -/
theorem strataSum_eq_tsum_gradedTerm (Q : G.ProdFun) (R : V) (n : ℕ) (β : ℝ) :
    G.strataSum Q R n β = ∑' τ : G.Derivation R, gradedTerm Q n β τ := rfl

/-- **The product of two graded sums is a sum over pairs of derivations.** -/
theorem tsum_prod_gradedTerm (Q : G.ProdFun) (R : V) (m n : ℕ) (β : ℝ) :
    ∑' p : G.Derivation R × G.Derivation R, gradedTerm Q m β p.1 * gradedTerm Q n β p.2
      = G.strataSum Q R m β * G.strataSum Q R n β := by
  rw [strataSum_eq_tsum_gradedTerm, strataSum_eq_tsum_gradedTerm,
    ENNReal.tsum_prod (f := fun a b => gradedTerm Q m β a * gradedTerm Q n β b)]
  exact (tsum_congr fun _ => ENNReal.tsum_mul_left).trans ENNReal.tsum_mul_right

/-- **Off the realised sizes the graded sum vanishes**: no derivation has that size. -/
theorem strataSum_eq_zero_of_not_mem_attainableSizes (Q : G.ProdFun) {R : V} {n : ℕ}
    (h : n ∉ G.attainableSizes R) (β : ℝ) : G.strataSum Q R n β = 0 := by
  rw [strataSum_eq_tsum_gradedTerm]
  exact ENNReal.tsum_eq_zero.mpr fun τ => gradedTerm_of_ne Q β fun hc => h ⟨τ, hc⟩

/-- **The two-sided `o(n)` statement for the graded sums at a rule**: at every slack, past some
size, the logarithm of the graded sum at a realised size is within that slack times the size of the
growth rate times the size. The growth rate here is `realPressure`, which reads `0` where the
pressure is `⊥` or `⊤`. -/
def StrataLogRate (G : Skeleton V) (Q : G.ProdFun) (R : V) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ∈ G.attainableSizes R, N ≤ n →
    |Real.log (G.strataSum Q R n β).toReal - G.realPressure Q R β * n| ≤ ε * n

/-! ### A fragment with two holes at its own rule -/

/-- **A rejoining fragment** at the rule `R`: a partial derivation from `R` carrying two distinct
distinguished holes at `R` itself and no other hole — so every subtree hanging off it is already a
complete derivation. -/
structure Rejoin (G : Skeleton V) (R : V) where
  /-- The fragment. -/
  toFragment : BlockLift.Fragment G R
  /-- The first distinguished hole, at the root's own rule. -/
  left : toFragment.Hole R
  /-- The second distinguished hole, at the root's own rule. -/
  right : toFragment.Hole R
  /-- The two distinguished holes are distinct. -/
  left_ne_right : left ≠ right
  /-- There is no other hole. -/
  holes_eq_left_or_right : ∀ (S : V) (t : toFragment.Hole S),
    (⟨S, t⟩ : Σ S, toFragment.Hole S) ≠ ⟨R, left⟩ →
    (⟨S, t⟩ : Σ S, toFragment.Hole S) ≠ ⟨R, right⟩ → False

namespace Rejoin

variable {R : V}

/-- **The size of a rejoining fragment**: the number of production applications of its fragment,
counting the nodes of the complete subtrees hanging off it. -/
def size (γ : G.Rejoin R) : ℕ := γ.toFragment.order

/-- **A rejoining fragment applies at least one production**: the bare fragment carries at most one
hole at a rule, so it cannot carry two distinct ones. -/
theorem one_le_size (γ : G.Rejoin R) : 1 ≤ γ.size := by
  rcases Nat.eq_zero_or_pos γ.size with h | h
  · exact absurd
      (BlockLift.Fragment.eq_of_order_eq_zero_hole γ.toFragment h γ.left γ.right)
      γ.left_ne_right
  · exact h

/-- **The family that plugs a pair of derivations in**: the first derivation at the first
distinguished hole and the second at the second; the structure leaves no other hole. The types of
holes carry no decidable equality, so the comparisons are the classical ones. -/
noncomputable def fillFun (γ : G.Rejoin R) (σ τ : G.Derivation R) (S : V)
    (t : γ.toFragment.Hole S) : G.Derivation S :=
  @dite _ ((⟨S, t⟩ : Σ S, γ.toFragment.Hole S) = ⟨R, γ.left⟩) (Classical.propDecidable _)
    (fun h => cast (congrArg G.Derivation (congrArg Sigma.fst h).symm) σ)
    (fun h => @dite _ ((⟨S, t⟩ : Σ S, γ.toFragment.Hole S) = ⟨R, γ.right⟩)
      (Classical.propDecidable _)
      (fun h' => cast (congrArg G.Derivation (congrArg Sigma.fst h').symm) τ)
      (fun h' => (γ.holes_eq_left_or_right S t h h').elim))

/-- At the first distinguished hole the family gives the first derivation. -/
theorem fillFun_left (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    γ.fillFun σ τ R γ.left = σ :=
  dif_pos rfl

/-- At the second distinguished hole the family gives the second derivation. -/
theorem fillFun_right (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    γ.fillFun σ τ R γ.right = τ := by
  have hne : (⟨R, γ.right⟩ : Σ S, γ.toFragment.Hole S) ≠ ⟨R, γ.left⟩ := fun h =>
    γ.left_ne_right (eq_of_heq (Sigma.mk.inj h).2).symm
  rw [fillFun, dif_neg hne]
  exact dif_pos rfl

/-- **Plugging a pair of complete derivations into a rejoining fragment**: the first at the first
distinguished hole and the second at the second. -/
noncomputable def fill (γ : G.Rejoin R) (σ τ : G.Derivation R) : G.Derivation R :=
  γ.toFragment.fill (γ.fillFun σ τ)

/-- **Plugging a pair in is injective**: two distinct pairs give two distinct derivations. This is
the reversibility a count over pairs needs — nothing is collapsed. -/
theorem fill_injective (γ : G.Rejoin R) :
    Function.Injective fun p : G.Derivation R × G.Derivation R => γ.fill p.1 p.2 := by
  intro p q h
  have key := BlockLift.Fragment.fill_injective γ.toFragment _ _ h
  have hl : γ.fillFun p.1 p.2 R γ.left = γ.fillFun q.1 q.2 R γ.left := by rw [key]
  have hr : γ.fillFun p.1 p.2 R γ.right = γ.fillFun q.1 q.2 R γ.right := by rw [key]
  rw [fillFun_left, fillFun_left] at hl
  rw [fillFun_right, fillFun_right] at hr
  exact Prod.ext hl hr

/-- **The connecting factor of a rejoining fragment at an order**: its own factor raised to the
order. -/
noncomputable def connectingFactor (Q : G.ProdFun) (γ : G.Rejoin R) (β : ℝ) : ℝ :=
  (γ.toFragment.nodeProd Q) ^ β

/-- Unfolding the connecting factor. -/
theorem connectingFactor_eq (Q : G.ProdFun) (γ : G.Rejoin R) (β : ℝ) :
    γ.connectingFactor Q β = (γ.toFragment.nodeProd Q) ^ β := rfl

/-- The connecting factor is positive at strictly positive rows. -/
theorem connectingFactor_pos {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (γ : G.Rejoin R) (β : ℝ) :
    0 < γ.connectingFactor Q β :=
  Real.rpow_pos_of_pos (BlockLift.Fragment.nodeProd_pos hQ γ.toFragment) β

/-- **The size of the result**: the fragment's own production nodes plus the two sizes. -/
theorem nodeCount_fill (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    DerivationLaw.nodeCount (γ.fill σ τ) =
      γ.size + (DerivationLaw.nodeCount σ + DerivationLaw.nodeCount τ) := by
  classical
  rw [fill, BlockLift.Fragment.nodeCount_fill,
    BlockLift.Fragment.sum_hole_eq_of_eq_zero_pair γ.toFragment
      (fun S t => DerivationLaw.nodeCount (γ.fillFun σ τ S t)) γ.left γ.right
      γ.left_ne_right ?_, fillFun_left, fillFun_right]
  · rfl
  · intro S t h h'
    exact (γ.holes_eq_left_or_right S t h h').elim

/-- **The likelihood of the result**: the fragment's own factor times the two likelihoods. -/
theorem prob_fill (Q : G.ProdFun) (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    (γ.fill σ τ).prob Q = γ.toFragment.nodeProd Q * (σ.prob Q * τ.prob Q) := by
  classical
  rw [fill, BlockLift.Fragment.prob_fill,
    BlockLift.Fragment.prod_hole_eq_of_eq_one_pair γ.toFragment
      (fun S t => (γ.fillFun σ τ S t).prob Q) γ.left γ.right γ.left_ne_right ?_,
    fillFun_left, fillFun_right]
  intro S t h h'
  exact (γ.holes_eq_left_or_right S t h h').elim

/-- The size of a pair plugged into a rejoining fragment is realised. -/
theorem mem_attainableSizes_fill (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    DerivationLaw.nodeCount (γ.fill σ τ) ∈ G.attainableSizes R :=
  ⟨γ.fill σ τ, rfl⟩

/-- The size of a pair plugged into a rejoining fragment is positive. -/
theorem pos_nodeCount_fill (γ : G.Rejoin R) (σ τ : G.Derivation R) :
    0 < DerivationLaw.nodeCount (γ.fill σ τ) := by
  classical
  rw [γ.nodeCount_fill σ τ]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans γ.one_le_size (Nat.le_add_right _ _))

/-- **The graded sums are supermultiplicative up to the fragment's shift and connecting factor.**
Plugging a pair of derivations into the fragment is injective, adds the two sizes to the fragment's
own count and multiplies the two likelihoods by the fragment's own factor, so the sum over pairs is
under the sum over the derivations of the total size. Here `Q` is strictly positive and `β ≥ 0`. -/
theorem connectingFactor_mul_strataSum_mul_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (γ : G.Rejoin R) {β : ℝ} (hβ : 0 ≤ β) (m n : ℕ) :
    ENNReal.ofReal (γ.toFragment.nodeProd Q) ^ β *
        (G.strataSum Q R m β * G.strataSum Q R n β)
      ≤ G.strataSum Q R (m + n + γ.size) β := by
  classical
  have hterm : ∀ p : G.Derivation R × G.Derivation R,
      ENNReal.ofReal (γ.toFragment.nodeProd Q) ^ β *
          (gradedTerm Q m β p.1 * gradedTerm Q n β p.2)
        ≤ gradedTerm Q (m + n + γ.size) β (γ.fill p.1 p.2) := by
    rintro ⟨σ, τ⟩
    by_cases h1 : DerivationLaw.nodeCount σ = m
    · by_cases h2 : DerivationLaw.nodeCount τ = n
      · have hsize : DerivationLaw.nodeCount (γ.fill σ τ) = m + n + γ.size := by
          rw [γ.nodeCount_fill σ τ, h1, h2]
          omega
        have hnp : 0 ≤ γ.toFragment.nodeProd Q :=
          (BlockLift.Fragment.nodeProd_pos hQ γ.toFragment).le
        have hσ : 0 ≤ σ.prob Q := (RootConditioning.prob_pos hQ σ).le
        rw [gradedTerm_of_eq Q β hsize, gradedTerm_of_eq Q β h1, gradedTerm_of_eq Q β h2,
          γ.prob_fill Q σ τ, ENNReal.ofReal_mul hnp, ENNReal.ofReal_mul hσ,
          ENNReal.mul_rpow_of_nonneg _ _ hβ, ENNReal.mul_rpow_of_nonneg _ _ hβ]
      · rw [gradedTerm_of_ne Q β h2, mul_zero, mul_zero]
        exact zero_le
    · rw [gradedTerm_of_ne Q β h1, zero_mul, mul_zero]
      exact zero_le
  calc ENNReal.ofReal (γ.toFragment.nodeProd Q) ^ β *
        (G.strataSum Q R m β * G.strataSum Q R n β)
      = ∑' p : G.Derivation R × G.Derivation R,
          ENNReal.ofReal (γ.toFragment.nodeProd Q) ^ β *
            (gradedTerm Q m β p.1 * gradedTerm Q n β p.2) := by
        rw [← tsum_prod_gradedTerm Q R m n β, ENNReal.tsum_mul_left]
    _ ≤ ∑' p : G.Derivation R × G.Derivation R,
          gradedTerm Q (m + n + γ.size) β (γ.fill p.1 p.2) := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' t : G.Derivation R, gradedTerm Q (m + n + γ.size) β t :=
        ENNReal.tsum_comp_le_tsum_of_injective γ.fill_injective _
    _ = G.strataSum Q R (m + n + γ.size) β :=
        (strataSum_eq_tsum_gradedTerm Q R (m + n + γ.size) β).symm

/-- **The graded sums in the form the Fekete engine consumes**: shifted supermultiplicativity along
the realised sizes, with the fragment's number of production nodes as the shift and its own factor
at the order as the connecting factor. Here `Q` is strictly positive and `β ≥ 0`. -/
theorem shiftedSupermul {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (γ : G.Rejoin R) {β : ℝ}
    (hβ : 0 ≤ β) :
    ShiftedSupermul (fun n => (G.strataSum Q R n β).toReal) (G.attainableSizes R) γ.size
      (γ.connectingFactor Q β) := by
  classical
  refine ⟨γ.connectingFactor_pos hQ β, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨τ, hτ⟩ := hn
    exact ENNReal.toReal_pos (strataSum_pos_of_derivation Q β τ hτ (RootConditioning.prob_pos hQ
        τ)).ne'
      (strataSum_ne_top_of_isPositiveLaw hQ R n β)
  · intro m hm n hn
    obtain ⟨σ, hσ⟩ := hm
    obtain ⟨τ, hτ⟩ := hn
    refine ⟨γ.fill σ τ, ?_⟩
    rw [γ.nodeCount_fill σ τ, hσ, hτ]
    omega
  · intro m _ n _
    have hnp : 0 < γ.toFragment.nodeProd Q := BlockLift.Fragment.nodeProd_pos hQ γ.toFragment
    have hwe : ENNReal.ofReal (γ.toFragment.nodeProd Q) ^ β
        = ENNReal.ofReal (γ.connectingFactor Q β) := by
      rw [connectingFactor_eq, ENNReal.ofReal_rpow_of_pos hnp]
    have key := γ.connectingFactor_mul_strataSum_mul_le hQ hβ m n
    rw [hwe] at key
    have hnetop : ENNReal.ofReal (γ.connectingFactor Q β) *
        (G.strataSum Q R m β * G.strataSum Q R n β) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (strataSum_ne_top_of_isPositiveLaw hQ R m β)
          (strataSum_ne_top_of_isPositiveLaw hQ R n β))
    have h := (ENNReal.toReal_le_toReal hnetop
      (strataSum_ne_top_of_isPositiveLaw hQ R (m + n + γ.size) β)).mpr key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (γ.connectingFactor_pos hQ β).le] at h

end Rejoin

/-! ### The Fekete limit is the growth rate -/

section Identify

/-- **An affine upper bound on the logarithms of the graded sums** above the growth rate: at a rate
strictly above the growth rate at a rule, one constant puts every logarithm of a graded sum at a
realised size under the affine function of that rate. Here `Q` is strictly positive. -/
theorem exists_affine_log_strataSum_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (R : V) (β M : ℝ)
    (hM : G.pressure Q R β < (M : EReal)) :
    ∃ B : ℝ, ∀ n ∈ G.attainableSizes R,
      Real.log (G.strataSum Q R n β).toReal ≤ M * n + B := by
  classical
  obtain ⟨K, h1K, hKtop, hKb⟩ :=
    exists_const_strataSum_le hQ β M {R} fun T hT => by
      rw [Finset.mem_singleton.mp hT]; exact hM
  have hK0 : K ≠ 0 := fun h => absurd (h ▸ h1K) (by simp)
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos hK0 hKtop
  refine ⟨Real.log K.toReal, fun n hn => ?_⟩
  obtain ⟨τ, hτ⟩ := id hn
  have hpos : 0 < G.strataSum Q R n β :=
    strataSum_pos_of_derivation Q β τ hτ (RootConditioning.prob_pos hQ τ)
  have hne : G.strataSum Q R n β ≠ ⊤ := strataSum_ne_top_of_isPositiveLaw hQ R n β
  have hreal : (G.strataSum Q R n β).toReal ≤ K.toReal * Real.exp (M * n) := by
    have h := (ENNReal.toReal_le_toReal hne
      (ENNReal.mul_ne_top hKtop ENNReal.ofReal_ne_top)).mpr
      (hKb R (Finset.mem_singleton_self R) n)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  calc Real.log (G.strataSum Q R n β).toReal
      ≤ Real.log (K.toReal * Real.exp (M * n)) :=
        Real.log_le_log (ENNReal.toReal_pos hpos.ne' hne) hreal
    _ = Real.log K.toReal + M * n := by
        rw [Real.log_mul hKpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    _ = M * n + Real.log K.toReal := by ring

/-- The exponential growth rate of the exponential of a rate is that rate. -/
theorem expGrowthSup_ofReal_exp (a : ℝ) :
    expGrowthSup (fun n : ℕ => ENNReal.ofReal (Real.exp (a * n))) = (a : EReal) := by
  have hfun : (fun n : ℕ => ENNReal.ofReal (Real.exp (a * n)))
      = fun n : ℕ => ((a : EReal) * (n : ℕ)).exp := by
    funext n
    rw [ExpGrowth.exp_coe_mul_natCast]
  rw [hfun]
  exact expGrowthSup_exp

/-- **The Fekete limit of a rejoining fragment's graded sums is the growth rate at the rule.** It is
under the slope of every affine upper bound, hence under the growth rate; and the growth rate is
under it because the graded sums vanish off the realised sizes. Here `Q` is strictly positive, `β ≥
0`, the rule `R` has a complete derivation and its growth rate at `β` is finite. -/
theorem Rejoin.feketeLim_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V} (γ : G.Rejoin R)
    (σ₀ : G.Derivation R) {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q R β ≠ ⊥)
    (htop : G.pressure Q R β ≠ ⊤) :
    feketeLim (logShift (fun n => (G.strataSum Q R n β).toReal) γ.size (γ.connectingFactor Q β))
        (shiftSet (G.attainableSizes R) γ.size)
      = G.realPressure Q R β := by
  classical
  have hρ : ((G.realPressure Q R β : ℝ) : EReal) = G.pressure Q R β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htop hbot
  have H : ShiftedSupermul (fun n => (G.strataSum Q R n β).toReal) (G.attainableSizes R) γ.size
      (γ.connectingFactor Q β) := γ.shiftedSupermul hQ hβ
  have hn₁ : DerivationLaw.nodeCount (γ.fill σ₀ σ₀) ∈ G.attainableSizes R :=
    γ.mem_attainableSizes_fill σ₀ σ₀
  have hn₁pos : 0 < DerivationLaw.nodeCount (γ.fill σ₀ σ₀) :=
    γ.pos_nodeCount_fill σ₀ σ₀
  set L : ℝ := feketeLim (logShift (fun n => (G.strataSum Q R n β).toReal) γ.size
      (γ.connectingFactor Q β))
    (shiftSet (G.attainableSizes R) γ.size) with hLdef
  have hup : ∀ M : ℝ, G.realPressure Q R β < M → L ≤ M := by
    intro M hM
    have hMp : G.pressure Q R β < (M : EReal) := by
      rw [← hρ]
      exact EReal.coe_lt_coe_iff.mpr hM
    obtain ⟨B, hB⟩ := exists_affine_log_strataSum_le hQ R β M hMp
    rw [hLdef]
    exact feketeLim_logShift_le H hB hn₁ hn₁pos
  have hLρ : L ≤ G.realPressure Q R β := by
    by_contra hcon
    rw [not_le] at hcon
    have h2 := hup ((G.realPressure Q R β + L) / 2) (by linarith)
    linarith
  have hlow : ∀ ε : ℝ, 0 < ε → G.realPressure Q R β ≤ L + ε := by
    intro ε hε
    obtain ⟨B, hB⟩ := exists_affine_log_strataSum_le hQ R β (G.realPressure Q R β + 1) (by
      rw [← hρ]
      exact EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨N, hN⟩ := exists_forall_abs_log_sub_le H hB hn₁ hn₁pos hε
    have hev : ∀ᶠ n : ℕ in atTop, G.strataSum Q R n β
        ≤ 1 * ENNReal.ofReal (Real.exp ((L + ε) * n)) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [one_mul]
      by_cases hmem : n ∈ G.attainableSizes R
      · obtain ⟨τ, hτ⟩ := id hmem
        have hpos : 0 < G.strataSum Q R n β :=
          strataSum_pos_of_derivation Q β τ hτ (RootConditioning.prob_pos hQ τ)
        have hne : G.strataSum Q R n β ≠ ⊤ := strataSum_ne_top_of_isPositiveLaw hQ R n β
        have hcpos : 0 < (G.strataSum Q R n β).toReal := ENNReal.toReal_pos hpos.ne' hne
        have habs := hN n hmem hn
        rw [abs_le, ← hLdef] at habs
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hlog : Real.log (G.strataSum Q R n β).toReal ≤ (L + ε) * n := by
          nlinarith [habs.2]
        calc G.strataSum Q R n β = ENNReal.ofReal (G.strataSum Q R n β).toReal :=
              (ENNReal.ofReal_toReal hne).symm
          _ ≤ ENNReal.ofReal (Real.exp ((L + ε) * n)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc (G.strataSum Q R n β).toReal
                  = Real.exp (Real.log (G.strataSum Q R n β).toReal) := (Real.exp_log hcpos).symm
                _ ≤ Real.exp ((L + ε) * n) := Real.exp_le_exp.mpr hlog
      · rw [strataSum_eq_zero_of_not_mem_attainableSizes Q hmem β]
        exact zero_le
    have hgr : G.pressure Q R β ≤ ((L + ε : ℝ) : EReal) := by
      calc G.pressure Q R β = expGrowthSup (fun n => G.strataSum Q R n β) := G.pressure_eq Q R β
        _ ≤ expGrowthSup (fun n : ℕ => ENNReal.ofReal (Real.exp ((L + ε) * n))) :=
            expGrowthSup_le_of_eventually_le ENNReal.one_ne_top hev
        _ = ((L + ε : ℝ) : EReal) := expGrowthSup_ofReal_exp (L + ε)
    rw [← hρ] at hgr
    exact EReal.coe_le_coe_iff.mp hgr
  exact le_antisymm hLρ (le_of_forall_pos_le_add fun ε hε => hlow ε hε)

end Identify

section Transfer

/-- **A rejoining fragment gives the two-sided `o(n)` statement along the realised sizes.** The
graded sums are supermultiplicative up to the fragment's shift and connecting factor, and the Fekete
limit of the shifted logarithms is the growth rate at the rule. Here `Q` is strictly positive,
`β ≥ 0`, the rule `R` has a complete derivation and its growth rate at `β` is finite. -/
theorem strataLogRate_of_rejoin {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V} (γ : G.Rejoin R)
    (σ₀ : G.Derivation R) {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q R β ≠ ⊥)
    (htop : G.pressure Q R β ≠ ⊤) : G.StrataLogRate Q R β := by
  classical
  intro ε hε
  have hρ : ((G.realPressure Q R β : ℝ) : EReal) = G.pressure Q R β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htop hbot
  obtain ⟨B, hB⟩ := exists_affine_log_strataSum_le hQ R β (G.realPressure Q R β + 1) (by
    rw [← hρ]
    exact EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨N, hN⟩ := exists_forall_abs_log_sub_le (γ.shiftedSupermul hQ hβ) hB
    (γ.mem_attainableSizes_fill σ₀ σ₀) (γ.pos_nodeCount_fill σ₀ σ₀) hε
  refine ⟨N, fun n hn hNn => ?_⟩
  rw [← γ.feketeLim_eq hQ σ₀ hβ hbot htop]
  exact hN n hn hNn

end Transfer

end Skeleton

end PricedGrammars
