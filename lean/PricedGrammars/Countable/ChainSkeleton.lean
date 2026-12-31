/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.WalkSkeleton

/-!
# Chain grammars: the charged operator, the mean matrix and the finishing probabilities along a
chain

A *chain grammar* has rules `R_0, R_1, …` (the naturals), and every production of `R_n` references
only `R_{n+1}`. It is given by per-level data: at level `n` a countable nonempty type `P n` of
productions, and at each production `p` its number `k n p` of references to the next level (a
production with `k n p = 0` is terminal). `CountableSkeleton.chain P k` is the countable skeleton.

On a chain every object of the countable pricing becomes a recurrence along the levels: the
charged operator at `R_n` reads only the value at `R_{n+1}`, so the fixed points are the solutions
of a backward recurrence; the mean matrix of a row function is a shift scaled by the chain means
`mn_n = Σ_p Q(p|R_n)·k n p`, its powers are products of chain means, the expected charge is a series
of charges per node multiplied by these products, and the harmonic vectors solve `mn_n·h(n+1) =
h(n)`; the spine at a fixed point of share scale one stops at `R_n` with probability `d(n)/x(n)`,
and its escape probability is the infinite product of the complementary probabilities. A last
section adds a terminal leaf `T_n` beside every level (`CountableSkeleton.chainWithLeaves`): a
production of `R_n` may also reference `T_n`, whose productions are all terminal.

## Main definitions

* `CountableSkeleton.chain` — the chain skeleton of per-level production types and reference
  counts.
* `CountableSkeleton.passStop` — the pass/stop chain, `R_n → a | ⟨R_{n+1}⟩`.
* `CountableSkeleton.chainPricingStep` — the charged operator at `R_n` as a function of the value at
  `R_{n+1}`.
* `CountableSkeleton.chainMean` — the chain mean `mn_n = Σ_p Q(p|R_n)·k n p` of a row function.
* `CountableSkeleton.chainWithLeaves` — the chain with a terminal leaf at every level, on the rule
  type `ℕ ⊕ ℕ`.

## Main results

* `CountableSkeleton.chain_isProductive_iff` — `R_n` is productive iff some level `j ≥ n` has a
  terminal production; no hypothesis.
* `CountableSkeleton.chain_chargedPhiAtShares_apply`,
  `CountableSkeleton.chain_chargedPhiAtShares_eq_iff`, `CountableSkeleton.chain_isSolvedCharge_iff`
  — the charged operator at `R_n` is `chainPricingStep` at `x(n+1)`, so the fixed points (the solved
  charges) are the solutions (finite and positive) of the backward recurrence; any charge, any
  shares.
* `CountableSkeleton.chain_meanMatrix_pow_apply`,
  `CountableSkeleton.chain_meanMatrix_pow_smul_apply` — the powers of the mean matrix of any row
  function are products of chain means along the chain;
  `CountableSkeleton.chain_linftySpectralRadius_of_chainMean_eq` — a constant chain mean `c` is
  the `ℓ∞` spectral radius.
* `CountableSkeleton.chain_expectedCharge_apply`,
  `CountableSkeleton.chain_expectedCharge_eq` — the expected charge
  `Σ_j (Π_{i<j} mn_{n+i})·d(n+j)`, and its recurrence `Γ̄(n) = d(n) + mn_n·Γ̄(n+1)`; any charge,
  any row function.
* `CountableSkeleton.chain_isHarmonic_iff`, `CountableSkeleton.chain_harmonicPart_apply` — the
  harmonic vectors solve `mn_n·h(n+1) = h(n)`, and the harmonic part at a vector is the infimum of
  the products along the chain.
* `CountableSkeleton.IsSolvedCharge.chain_escapeProbability_eq` — at a solved charge, at shares of
  share scale one at every rule, the spine's escape probability at `R_n` is
  `⨅_j Π_{i<j} (1 − d(n+i)/x(n+i))`; `CountableSkeleton.IsSolvedCharge.chain_isExactAt_iff` reads
  exactness as the vanishing of these products at every level.
* `CountableSkeleton.IsSolvedCharge.chain_isExactAt_iff_tsum_inv_eq_top` — at a solved charge of
  a share profile, with a charge floor, a bounded charge and a production referencing the next
  level at every level: exact iff `Σ_n 1/x(n) = ∞`.
* `CountableSkeleton.chain_component_eq`, `CountableSkeleton.chain_strictAnti_toComponent`,
  `CountableSkeleton.chain_not_isClassWF` — the components of a chain are single rules; with a
  referencing production at every level they descend strictly, so the chain is not in class WF.
* `CountableSkeleton.chain_generatingMap_apply`,
  `CountableSkeleton.chain_extinctionVector_eq_of_linear` — the tree system along the chain, and
  on a linear chain (at most one reference per production) of a law, the finishing probability
  `q(n) = 1 − ⨅_j Π_{i<j} mn_{n+i}`.
* `CountableSkeleton.chainWithLeaves_chargedPhiAtShares_inr`,
  `CountableSkeleton.chainWithLeaves_chargedPhiAtShares_inl`,
  `CountableSkeleton.chainWithLeaves_expectedCharge_inl`,
  `CountableSkeleton.chainWithLeaves_extinctionVector_inr` — with leaves: a leaf is priced at its
  rule floor at every vector, the charged operator at `R_n` reads `x(R_{n+1})` and `x(T_n)`, the
  expected charge solves `Γ̄(R_n) = d(R_n) + mk_n·Γ̄(R_{n+1}) + ml_n·d(T_n)`, and a law finishes
  at every leaf.
* `CountableSkeleton.chain_transpose_meanMatrix_smul_zero`,
  `CountableSkeleton.chain_transpose_meanMatrix_smul_succ` — on any chain the transposed mean matrix
  shifts a vector up by one level, scaled by the chain mean, and leaves nothing at the first level.

## Modeling decisions

* **Per-level data.** The rules are `ℕ`; level `n` has its own production type `P n`, so the
  productions of a rule may differ from level to level and may be infinitely many; the references of
  a production are only to the next level, counted by `k n p`. This is the chain grammar of the
  countable theory.
* **Leaves as a second copy of `ℕ`.** In `chainWithLeaves` the rules are `ℕ ⊕ ℕ`, `inl n` the
  chain rule `R_n` and `inr n` its leaf `T_n`; the productions are `P n` and `L n`, and a
  production of `R_n` carries `k n p` references to `R_{n+1}` and `l n p` to `T_n`.
* **Charges, shares and laws are functions on the rules.** On `chain` they are passed as functions
  `∀ n, P n → …`, which are the charges, shares and row functions of the chain skeleton by
  definition.
* **Values in `[0, ∞]`.** Products and infima are taken in `ℝ≥0∞`; the infinite product along the
  chain is written as the infimum of the finite products, which is its limit when the factors are
  at most one.

## Scope

Only chains in the sense above, with or without one terminal leaf per level: a production
referencing any other rule (a hub, a return to `R_0`, a rule two levels up) is not covered (walks
and disjoint unions have their own modules). Nothing here computes a fixed point of a particular
chain. The sum form of the criterion needs a production referencing the next level at every level:
where a level has none, the escape products at that level and at every level before it vanish
whatever the sum of `1/x`. Its proof uses the bounded charge for exact ⇒ divergent sum and the floor
for the converse; whether either can be dropped is not decided here. On chains with leaves the
powers of the mean matrix, the harmonic part and the spine are not restated.

## Tags

countable skeleton, chain grammar, varying environment, recurrence, charged operator, mean matrix,
harmonic part, escape probability, finishing probabilities
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

/-- **The chain skeleton** of per-level data: rules `R_n`, `n : ℕ`; the productions of `R_n` are
`P n`, and a production `p` of `R_n` references `R_{n+1}` exactly `k n p` times and no other
rule. -/
abbrev chain (P : ℕ → Type*) [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] (k : ∀ n, P n → ℕ) :
    CountableSkeleton ℕ where
  Production := P
  countable := inferInstance
  nonempty := inferInstance
  mult n p := Finsupp.single (n + 1) (k n p)

/-- **The pass/stop chain** `R_n → a | ⟨R_{n+1}⟩`: at every level the productions are `Bool`,
`false` the terminal `a` and `true` the single reference to `R_{n+1}`. -/
abbrev passStop : CountableSkeleton ℕ := chain (fun _ => Bool) fun _ b => b.toNat

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] (k : ∀ n, P n → ℕ)

/-- **The charged operator along the chain**: at shares `m` and charge `γ`, the value
`(Σ_p m_p/(γ(p) + k n p·u))⁻¹` of the charged operator at `R_n` when `R_{n+1}` is priced at `u`. -/
def chainPricingStep (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞) (n : ℕ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  (∑' p, m n p / ((γ n p : ℝ≥0∞) + k n p * u))⁻¹

/-- **The chain mean** `mn_n = Σ_p Q(p|R_n)·k n p` of a row function at level `n`: the expected
number of references to `R_{n+1}` at a node of `R_n` when `Q` is a probability row there. -/
def chainMean (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑' p, Q n p * k n p

/-! ### References and productivity -/

theorem chain_mult_apply (n : ℕ) (p : P n) (S : ℕ) :
    (chain P k).mult n p S = if S = n + 1 then k n p else 0 := by
  simp [Finsupp.single_apply, eq_comm]

/-- **Productivity along a chain**: `R_n` is productive iff some level `j ≥ n` has a terminal
production. -/
theorem chain_isProductive_iff {n : ℕ} :
    (chain P k).IsProductive n ↔ ∃ j, n ≤ j ∧ ∃ p : P j, k j p = 0 := by
  constructor
  · intro h
    induction h with
    | @step n p _ ih =>
      by_cases hp : k n p = 0
      · exact ⟨n, le_rfl, p, hp⟩
      · obtain ⟨j, hj, q, hq⟩ := ih (n + 1) (by simpa [chain_mult_apply] using hp)
        exact ⟨j, by omega, q, hq⟩
  · rintro ⟨j, hn, p, hp⟩
    suffices h : ∀ d n, n + d = j → (chain P k).IsProductive n from h (j - n) n (by omega)
    intro d
    induction d with
    | zero =>
      intro n hnd
      obtain rfl : n = j := by omega
      exact .step p fun S hS => by simp [hp] at hS
    | succ d ih =>
      intro n hnd
      have h1 := ih (n + 1) (by omega)
      exact .step (Classical.arbitrary (P n)) fun S hS => by
        rw [chain_mult_apply] at hS
        split_ifs at hS with hS'
        · exact hS' ▸ h1
        · exact absurd rfl hS

/-! ### The charged operator as a backward recurrence -/

variable {k}

/-- The production charge at `x` of a production of `R_n` is `γ(p) + k n p·x(n+1)`. -/
theorem chain_prodCharge (γ : ∀ n, P n → ℝ≥0) (x : ℕ → ℝ≥0∞) {n : ℕ} (p : P n) :
    (chain P k).prodCharge γ x p = γ n p + k n p * x (n + 1) := by
  rw [prodCharge_eq_tsum, tsum_eq_single (n + 1) fun S hS => by simp [hS]]
  simp

/-- **The charged operator at `R_n` reads only `x(n+1)`**: it is the pricing step at level `n`. -/
theorem chain_chargedPhiAtShares_apply (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain P k).chargedPhiAtShares γ m x n = chainPricingStep k γ m n (x (n + 1)) := by
  rw [chargedPhiAtShares_apply]
  simp only [chain_prodCharge]
  rfl

/-- **The fixed points of the charged operator on a chain are the solutions of the backward
recurrence** `x(n) = chainPricingStep n (x(n+1))`. -/
theorem chain_chargedPhiAtShares_eq_iff (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) :
    (chain P k).chargedPhiAtShares γ m x = x ↔ ∀ n, chainPricingStep k γ m n (x (n + 1)) = x n := by
  simp only [funext_iff, chain_chargedPhiAtShares_apply]

/-- **The solved charges of a chain**: the solutions of the backward recurrence that are finite
and positive at every level. -/
theorem chain_isSolvedCharge_iff (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) :
    (chain P k).IsSolvedCharge γ m x ↔
      (∀ n, 0 < x n) ∧ (∀ n, x n ≠ ⊤) ∧ ∀ n, chainPricingStep k γ m n (x (n + 1)) = x n := by
  rw [← chain_chargedPhiAtShares_eq_iff]
  exact ⟨fun h => ⟨h.pos, h.ne_top, h.fixed⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

omit [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] in
/-- The pricing step is monotone in the value at the next level. -/
theorem chainPricingStep_mono (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    Monotone (chainPricingStep k γ m n) := fun u v huv =>
  ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p =>
    ENNReal.div_le_div_left (by gcongr) _)

/-- The pricing output on a chain: `P_x(p|R_n) = m_p·x(n)/(γ(p) + k n p·x(n+1))`. -/
theorem chain_pricingOutput_apply (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) (n : ℕ) (p : P n) :
    (chain P k).pricingOutput γ m x n p = m n p * x n / (γ n p + k n p * x (n + 1)) := by
  rw [pricingOutput_apply, chain_prodCharge]

/-! ### The mean matrix: a scaled shift -/

/-- **The mean matrix of a chain** is the shift scaled by the chain means. -/
theorem chain_meanMatrix_apply (Q : ∀ n, P n → ℝ≥0∞) (n S : ℕ) :
    (chain P k).meanMatrix Q n S = if S = n + 1 then chainMean k Q n else 0 := by
  rw [meanMatrix_apply]
  split_ifs with h
  · subst h
    simp [chainMean]
  · simp [h]

/-- On a chain nothing references the first level. -/
theorem chain_transpose_meanMatrix_smul_zero (Q : ∀ n, P n → ℝ≥0∞) (y : ℕ → ℝ≥0∞) :
    (((chain P k).meanMatrix Q).transpose • y) 0 = 0 := by
  rw [NonnegKernel.smul_apply]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  rw [NonnegKernel.transpose_apply, chain_meanMatrix_apply, if_neg (by omega), zero_mul]

/-- On a chain the transposed mean matrix moves a vector up one level, scaled by the chain mean. -/
theorem chain_transpose_meanMatrix_smul_succ (Q : ∀ n, P n → ℝ≥0∞) (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (((chain P k).meanMatrix Q).transpose • y) (n + 1) = chainMean k Q n * y n := by
  rw [NonnegKernel.smul_apply, tsum_eq_single n fun m hm => by
    rw [NonnegKernel.transpose_apply, chain_meanMatrix_apply, if_neg (by omega), zero_mul]]
  rw [NonnegKernel.transpose_apply, chain_meanMatrix_apply, if_pos rfl]

/-- The mean matrix of a chain acting on a vector: `(M y)(n) = mn_n·y(n+1)`. -/
theorem chain_meanMatrix_smul_apply (Q : ∀ n, P n → ℝ≥0∞) (y : ℕ → ℝ≥0∞) (n : ℕ) :
    ((chain P k).meanMatrix Q • y) n = chainMean k Q n * y (n + 1) := by
  rw [NonnegKernel.smul_apply, tsum_eq_single (n + 1) fun S hS => by
    simp [chain_meanMatrix_apply, hS]]
  simp [chain_meanMatrix_apply]

/-- **The powers of the mean matrix of a chain**: `M^j(n, S)` is the product
`mn_n ⋯ mn_{n+j−1}` at `S = n + j` and `0` elsewhere. -/
theorem chain_meanMatrix_pow_apply (Q : ∀ n, P n → ℝ≥0∞) (j n S : ℕ) :
    ((chain P k).meanMatrix Q ^ j) n S =
      if S = n + j then ∏ i ∈ range j, chainMean k Q (n + i) else 0 := by
  induction j generalizing S with
  | zero => simp [NonnegKernel.one_apply, eq_comm]
  | succ j ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (n + j) fun T hT => by
      rw [ih, if_neg hT, zero_mul]]
    rw [ih, if_pos rfl, chain_meanMatrix_apply, prod_range_succ]
    by_cases hS : S = n + (j + 1)
    · rw [if_pos (by omega), if_pos hS]
    · rw [if_neg (by omega), if_neg hS, mul_zero]

/-- The powers of the mean matrix of a chain acting on a vector:
`(M^j y)(n) = (Π_{i<j} mn_{n+i})·y(n+j)`. -/
theorem chain_meanMatrix_pow_smul_apply (Q : ∀ n, P n → ℝ≥0∞) (y : ℕ → ℝ≥0∞) (j n : ℕ) :
    ((chain P k).meanMatrix Q ^ j • y) n = (∏ i ∈ range j, chainMean k Q (n + i)) * y (n + j) := by
  rw [NonnegKernel.smul_apply, tsum_eq_single (n + j) fun S hS => by
    rw [chain_meanMatrix_pow_apply, if_neg hS, zero_mul]]
  rw [chain_meanMatrix_pow_apply, if_pos rfl]

/-- The row mass of the `j`-th power of the mean matrix of a chain at `R_n` is the product of
the chain means `mn_n ⋯ mn_{n+j−1}`. -/
theorem chain_tsum_meanMatrix_pow_apply (Q : ∀ n, P n → ℝ≥0∞) (j n : ℕ) :
    ∑' S, ((chain P k).meanMatrix Q ^ j) n S = ∏ i ∈ range j, chainMean k Q (n + i) := by
  rw [tsum_eq_single (n + j) fun S hS => by rw [chain_meanMatrix_pow_apply, if_neg hS],
    chain_meanMatrix_pow_apply, if_pos rfl]

/-- **A chain of constant mean has that mean as its `ℓ∞` spectral radius**: if every chain mean of
`Q` is `c`, then `ρ_∞(M_Q) = c`; the chain form of
`CountableSkeleton.linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq`. -/
theorem chain_linftySpectralRadius_of_chainMean_eq (Q : ∀ n, P n → ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ n, chainMean k Q n = c) :
    NonnegKernel.linftySpectralRadius ((chain P k).meanMatrix Q) = c :=
  linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq fun n => by
    simpa [chainMean, refCount, Finsupp.degree_single] using hc n

/-! ### The expected charge and the harmonic vectors -/

/-- **The expected charge along a chain**: `Γ̄^γ_Q(n) = Σ_j (Π_{i<j} mn_{n+i})·d(n+j)`, with `d`
the charge per node of the row function. -/
theorem chain_expectedCharge_apply (γ : ∀ n, P n → ℝ≥0) (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    (chain P k).expectedCharge γ Q n =
      ∑' j, (∏ i ∈ range j, chainMean k Q (n + i)) * (chain P k).chargePerNode γ Q (n + j) := by
  simp only [expectedCharge, NonnegKernel.potential_apply, chain_meanMatrix_pow_smul_apply]

/-- **The expected charge solves the forward recurrence** `Γ̄(n) = d(n) + mn_n·Γ̄(n+1)`. -/
theorem chain_expectedCharge_eq (γ : ∀ n, P n → ℝ≥0) (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    (chain P k).expectedCharge γ Q n =
      (chain P k).chargePerNode γ Q n +
        chainMean k Q n * (chain P k).expectedCharge γ Q (n + 1) := by
  conv_lhs => rw [expectedCharge, NonnegKernel.potential_eq]
  rw [Pi.add_apply, chain_meanMatrix_smul_apply]
  rfl

/-- **The expected size along a chain**: `Σ_j Π_{i<j} mn_{n+i}`. -/
theorem chain_expectedSize_apply (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    (chain P k).expectedSize Q n = ∑' j, ∏ i ∈ range j, chainMean k Q (n + i) := by
  simp only [expectedSize, NonnegKernel.potential_apply, chain_meanMatrix_pow_smul_apply,
    Pi.one_apply, mul_one]

/-- **The harmonic vectors of a chain** solve `mn_n·h(n+1) = h(n)` at every level. -/
theorem chain_isHarmonic_iff (Q : ∀ n, P n → ℝ≥0∞) (h : ℕ → ℝ≥0∞) :
    ((chain P k).meanMatrix Q).IsHarmonic h ↔ ∀ n, chainMean k Q n * h (n + 1) = h n := by
  simp only [NonnegKernel.IsHarmonic, funext_iff, chain_meanMatrix_smul_apply]

/-- **The harmonic part along a chain** at a vector `x`, for the mean matrix of any row function:
`⨅_j (Π_{i<j} mn_{n+i})·x(n+j)`. -/
theorem chain_kernel_harmonicPart_apply (Q : ∀ n, P n → ℝ≥0∞) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    ((chain P k).meanMatrix Q).harmonicPart x n =
      ⨅ j, (∏ i ∈ range j, chainMean k Q (n + i)) * x (n + j) := by
  simp only [NonnegKernel.harmonicPart_apply, chain_meanMatrix_pow_smul_apply]

/-- **The harmonic part at a vector on a chain**: with `mn` the chain means of the pricing output
at `x`, `𝔥(n) = ⨅_j (Π_{i<j} mn_{n+i})·x(n+j)`. -/
theorem chain_harmonicPart_apply (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞) (x : ℕ → ℝ≥0∞)
    (n : ℕ) :
    (chain P k).harmonicPart γ m x n =
      ⨅ j, (∏ i ∈ range j, chainMean k ((chain P k).pricingOutput γ m x) (n + i)) * x (n + j) :=
  chain_kernel_harmonicPart_apply _ x n

/-! ### The spine along a chain: escape as an infinite product -/

section Spine

variable {γ : ∀ n, P n → ℝ≥0} {m : ∀ n, P n → ℝ≥0∞} {x : ℕ → ℝ≥0∞}

/-- **The affine recurrence at a solved charge of share scale one**:
`x(n) = d_x(n) + mn_n·x(n+1)`, with `d_x` and `mn` the charge per node and the chain means of the
pricing output at `x`. -/
theorem IsSolvedCharge.chain_eq_chargePerNode_add (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    x n = (chain P k).chargePerNode γ ((chain P k).pricingOutput γ m x) n +
      chainMean k ((chain P k).pricingOutput γ m x) n * x (n + 1) := by
  have h := congrFun (hx.eq_chargePerNode_add_meanMatrix_smul hm) n
  rwa [Pi.add_apply, chain_meanMatrix_smul_apply] at h

/-- At a solved charge of share scale one, the mass sent on to `R_{n+1}` is `x(n)` times the
probability that the spine does not stop at `R_n`: `mn_n·x(n+1) = x(n)·(1 − d_x(n)/x(n))`. -/
theorem IsSolvedCharge.chain_mean_mul_eq (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    chainMean k ((chain P k).pricingOutput γ m x) n * x (n + 1) =
      x n * (1 - (chain P k).spineKilling γ m x n) := by
  have heq := hx.chain_eq_chargePerNode_add hm n
  have hd : (chain P k).chargePerNode γ ((chain P k).pricingOutput γ m x) n ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top n) (heq ▸ le_self_add)
  rw [spineKilling_apply, ENNReal.mul_sub fun _ _ => hx.ne_top n, mul_one,
    ENNReal.mul_div_cancel (hx.pos n).ne' (hx.ne_top n)]
  exact ENNReal.eq_sub_of_add_eq hd (by rw [add_comm]; exact heq.symm)

/-- **Telescoping along the chain**: at a solved charge of share scale one,
`(Π_{i<j} mn_{n+i})·x(n+j) = x(n)·Π_{i<j} (1 − d_x(n+i)/x(n+i))`. -/
theorem IsSolvedCharge.chain_prod_mul_eq (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) (j n : ℕ) :
    (∏ i ∈ range j, chainMean k ((chain P k).pricingOutput γ m x) (n + i)) * x (n + j) =
      x n * ∏ i ∈ range j, (1 - (chain P k).spineKilling γ m x (n + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, prod_range_succ, mul_assoc, ← add_assoc,
      hx.chain_mean_mul_eq hm (n + j), ← mul_assoc, ih, mul_assoc]

/-- **The escape probability along a chain is an infinite product**: at a solved charge of share
scale one, `esc(n) = ⨅_j Π_{i<j} (1 − d_x(n+i)/x(n+i))`, the probability that the spine never
stops. -/
theorem IsSolvedCharge.chain_escapeProbability_eq (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    (chain P k).escapeProbability γ m x n =
      ⨅ j, ∏ i ∈ range j, (1 - (chain P k).spineKilling γ m x (n + i)) := by
  rw [escapeProbability_apply, chain_harmonicPart_apply]
  simp_rw [hx.chain_prod_mul_eq hm]
  rw [← ENNReal.mul_iInf_of_ne (hx.pos n).ne' (hx.ne_top n), mul_comm,
    ENNReal.mul_div_cancel_right (hx.pos n).ne' (hx.ne_top n)]

/-- **The harmonic part along a chain** at a solved charge of share scale one:
`𝔥(n) = x(n)·⨅_j Π_{i<j} (1 − d_x(n+i)/x(n+i))`. -/
theorem IsSolvedCharge.chain_harmonicPart_eq (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    (chain P k).harmonicPart γ m x n =
      x n * ⨅ j, ∏ i ∈ range j, (1 - (chain P k).spineKilling γ m x (n + i)) := by
  rw [chain_harmonicPart_apply]
  simp_rw [hx.chain_prod_mul_eq hm]
  rw [ENNReal.mul_iInf_of_ne (hx.pos n).ne' (hx.ne_top n)]

/-- **Exactness on a chain is the vanishing of the escape products**: at a solved charge of share
scale one, the shares are exact at `x` iff `⨅_j Π_{i<j} (1 − d_x(n+i)/x(n+i)) = 0` at every
level. -/
theorem IsSolvedCharge.chain_isExactAt_iff (hx : (chain P k).IsSolvedCharge γ m x)
    (hm : (chain P k).IsClosedShareProfile m) :
    (chain P k).IsExactAt γ m x ↔
      ∀ n, ⨅ j, ∏ i ∈ range j, (1 - (chain P k).spineKilling γ m x (n + i)) = 0 := by
  rw [isExactAt_iff, funext_iff]
  refine forall_congr' fun n => ?_
  rw [← hx.chain_escapeProbability_eq hm, Pi.zero_apply, hx.escapeProbability_eq_zero_iff]

/-- At a solved charge of a share profile, the spine stops with probability below one at a level
with a production that references the next level. -/
theorem IsSolvedCharge.chain_spineKilling_lt_one (hx : (chain P k).IsSolvedCharge γ m x)
    (hsp : (chain P k).IsShareProfile m) {n : ℕ} (hn : ∃ p : P n, k n p ≠ 0) :
    (chain P k).spineKilling γ m x n < 1 := by
  obtain ⟨p, hp⟩ := hn
  have hP : 0 < (chain P k).pricingOutput γ m x n p :=
    pricingOutput_pos (hsp.1 n p).1 (hx.pos n) hx.ne_top
  have hmn : 0 < chainMean k ((chain P k).pricingOutput γ m x) n :=
    (ENNReal.mul_pos hP.ne' (by exact_mod_cast hp)).trans_le
      (ENNReal.le_tsum (f := fun q => (chain P k).pricingOutput γ m x n q * (k n q : ℝ≥0∞)) p)
  have hpos : 0 < x n * (1 - (chain P k).spineKilling γ m x n) := by
    rw [← hx.chain_mean_mul_eq hsp.isClosedShareProfile n]
    exact ENNReal.mul_pos hmn.ne' (hx.pos (n + 1)).ne'
  exact tsub_pos_iff_lt.mp (ENNReal.mul_pos_iff.mp hpos).2

/-- At a solved charge, a bounded charge bounds the killing by `C/x(n)`. -/
theorem IsSolvedCharge.chain_spineKilling_le (hx : (chain P k).IsSolvedCharge γ m x) {C : ℝ≥0}
    (hC : ∀ n p, γ n p ≤ C) (n : ℕ) :
    (chain P k).spineKilling γ m x n ≤ C * (x n)⁻¹ := by
  rw [spineKilling_apply, div_eq_mul_inv]
  refine mul_le_mul_left ?_ _
  calc (chain P k).chargePerNode γ ((chain P k).pricingOutput γ m x) n
      ≤ ∑' p, (chain P k).pricingOutput γ m x n p * C :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right (by exact_mod_cast hC n p) _
    _ = C := by rw [ENNReal.tsum_mul_right, tsum_pricingOutput (hx.pos n) (hx.ne_top n)
          (congrFun hx.fixed n), one_mul]

/-- On a chain, a path of references climbs one level per step. -/
theorem chain_refs_iff {R S : ℕ} : (chain P k).Refs R S ↔ S = R + 1 ∧ ∃ p : P R, k R p ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    rw [chain_mult_apply] at hp
    split_ifs at hp with h
    · exact ⟨h, p, hp⟩
    · exact absurd rfl hp
  · rintro ⟨rfl, p, hp⟩
    exact ⟨p, by rwa [chain_mult_apply, if_pos rfl]⟩

/-- **The chain criterion in sum form**: at a solved charge of a share profile, with charges in
`[γ_min, γ_max]` (a charge floor and a bounded charge) and a production referencing the next level
at every level, the shares are exact at `x` iff `Σ_n 1/x(n) = ∞`. -/
theorem IsSolvedCharge.chain_isExactAt_iff_tsum_inv_eq_top
    (hx : (chain P k).IsSolvedCharge γ m x) (hsp : (chain P k).IsShareProfile m)
    (hfl : (chain P k).HasChargeFloor γ) (hbd : (chain P k).IsBoundedCharge γ)
    (hpass : ∀ n, ∃ p : P n, k n p ≠ 0) :
    (chain P k).IsExactAt γ m x ↔ ∑' n, (x n)⁻¹ = ⊤ := by
  have hfin : ∀ N, ∑ i ∈ range N, (x i)⁻¹ ≠ ⊤ := fun N =>
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.inv_ne_top.mpr (hx.pos i).ne'
  constructor
  · intro hex
    by_contra hs
    obtain ⟨C, hC⟩ := hbd
    have h0 := (hx.chain_isExactAt_iff hsp.isClosedShareProfile).mp hex 0
    simp only [zero_add] at h0
    refine (ENNReal.iInf_prod_one_sub_pos (fun i => hx.chain_spineKilling_lt_one hsp (hpass i))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) hs) ?_)).ne' h0
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => hx.chain_spineKilling_le hC i
  · intro hs
    refine hx.isExactAt_of_tsum_inv_eq_top hsp.isClosedShareProfile hfl fun ρ hρ => ?_
    have hρi : ∀ i, ρ i = ρ 0 + i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [(chain_refs_iff.mp (hρ i)).1, ih, add_assoc]
    have ht : ∑' i, (x (ρ i))⁻¹ = ∑' i, (x (i + ρ 0))⁻¹ :=
      tsum_congr fun i => by rw [hρi, add_comm]
    rw [ht]
    by_contra htail
    have := Summable.sum_add_tsum_nat_add' (f := fun i => (x i)⁻¹) (k := ρ 0) ENNReal.summable
    exact (ENNReal.add_ne_top.mpr ⟨hfin _, htail⟩) (this.trans hs)

end Spine

/-! ### Components: a chain is an infinite descending sequence of single rules -/

/-- On a chain, reaching only climbs the levels. -/
theorem chain_reach_le {n m : ℕ} (h : (chain P k).Reach n m) : n ≤ m := by
  induction h with
  | refl => exact le_rfl
  | tail _ hab ih =>
    rw [(chain_refs_iff.mp hab).1]
    exact ih.trans (Nat.le_succ _)

/-- **Every component of a chain is a single rule.** -/
theorem chain_component_eq (n : ℕ) : (chain P k).component n = {n} := by
  ext m
  refine ⟨fun h => le_antisymm (chain_reach_le h.2) (chain_reach_le h.1), ?_⟩
  intro hm
  rw [Set.mem_singleton_iff.mp hm]
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- **The components of a chain descend strictly along the levels**, when every level has a
production referencing the next. -/
theorem chain_strictAnti_toComponent (hpass : ∀ n, ∃ p : P n, k n p ≠ 0) :
    StrictAnti (chain P k).toComponent := by
  refine strictAnti_nat_of_succ_lt fun n => lt_of_le_of_ne ?_ fun h => ?_
  · exact toComponent_le_toComponent_iff.mpr
      (Relation.ReflTransGen.single (chain_refs_iff.mpr ⟨rfl, hpass n⟩))
  · have hm := toComponent_eq_toComponent_iff.mp h
    rw [chain_component_eq] at hm
    have := Set.mem_singleton_iff.mp hm
    omega

/-- **A chain is not in class WF**: its components are single rules forming an infinite strictly
descending sequence, when every level has a production referencing the next. -/
theorem chain_not_isClassWF (hpass : ∀ n, ∃ p : P n, k n p ≠ 0) :
    ¬ (chain P k).IsClassWF := by
  rintro ⟨-, hwf⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.wf.has_min (Set.range (chain P k).toComponent) ⟨_, 0, rfl⟩
  exact hmin _ ⟨n + 1, rfl⟩ (chain_strictAnti_toComponent hpass (Nat.lt_succ_self n))

/-! ### The tree system along a chain -/

/-- **The tree system along a chain**: `T_Q(s)(n) = Σ_p Q(p|R_n)·s(n+1)^{k n p}`. -/
theorem chain_generatingMap_apply (Q : ∀ n, P n → ℝ≥0∞) (s : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain P k).generatingMap Q s n = ∑' p, Q n p * s (n + 1) ^ k n p := by
  rw [generatingMap_apply]
  exact tsum_congr fun p => by
    rw [show (chain P k).mult n p = Finsupp.single (n + 1) (k n p) from rfl,
      Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero (s (n + 1)))]

/-- On a linear chain (at most one reference per production) the chain mean of a law is at most
one. -/
theorem chainMean_le_one_of_linear (Q : (chain P k).ProperLaw) (hlin : ∀ n p, k n p ≤ 1)
    (n : ℕ) : chainMean k Q.rows n ≤ 1 :=
  (ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (by exact_mod_cast hlin n p)).trans
    (Q.tsum_rows n).le

/-- **The tree system of a law on a linear chain**: `T_Q(s)(n) = (1 − mn_n) + mn_n·s(n+1)`, the
law stopping at `R_n` with probability `1 − mn_n`. -/
theorem chain_generatingMap_eq_of_linear (Q : (chain P k).ProperLaw) (hlin : ∀ n p, k n p ≤ 1)
    (s : ℕ → ℝ≥0∞) (n : ℕ) :
    (chain P k).generatingMap Q.rows s n =
      (1 - chainMean k Q.rows n) + chainMean k Q.rows n * s (n + 1) := by
  have hsplit : ∀ p : P n, Q.rows n p * s (n + 1) ^ k n p =
      Q.rows n p * ((1 - k n p : ℕ) : ℝ≥0∞) + Q.rows n p * k n p * s (n + 1) := fun p => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hlin n p) with h | h <;> simp [h]
  have hsum : ∑' p, Q.rows n p * ((1 - k n p : ℕ) : ℝ≥0∞) + chainMean k Q.rows n = 1 := by
    rw [chainMean, ← ENNReal.tsum_add, ← Q.tsum_rows n]
    refine tsum_congr fun p => ?_
    rw [← mul_add, ← Nat.cast_add, Nat.sub_add_cancel (hlin n p), Nat.cast_one, mul_one]
  rw [chain_generatingMap_apply]
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ← chainMean,
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (chainMean_le_one_of_linear Q hlin n)) hsum]

/-- **The finishing probabilities of a law on a linear chain**: `q(n) = 1 − ⨅_j Π_{i<j} mn_{n+i}`,
one minus the probability of never stopping. -/
theorem chain_extinctionVector_eq_of_linear (Q : (chain P k).ProperLaw)
    (hlin : ∀ n p, k n p ≤ 1) (n : ℕ) :
    (chain P k).extinctionVector Q.rows n = 1 - ⨅ j, ∏ i ∈ range j, chainMean k Q.rows (n + i) := by
  have hle := chainMean_le_one_of_linear Q hlin
  have hiter : ∀ j n, ((chain P k).generatingMap Q.rows)^[j] 0 n =
      1 - ∏ i ∈ range j, chainMean k Q.rows (n + i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro n
      rw [Function.iterate_succ_apply', chain_generatingMap_eq_of_linear Q hlin, ih,
        prod_range_succ', add_zero, ENNReal.mul_sub fun _ _ =>
          ne_top_of_le_ne_top ENNReal.one_ne_top (hle n), mul_one]
      simp_rw [show ∀ i, n + 1 + i = n + (i + 1) from fun i => by omega]
      have hprod : (∏ i ∈ range j, chainMean k Q.rows (n + (i + 1))) ≤ 1 :=
        prod_le_one' fun i _ => hle _
      rw [mul_comm (chainMean k Q.rows n)]
      exact tsub_add_tsub_cancel (hle n) (mul_le_of_le_one_left' hprod)
  rw [extinctionVector_apply_eq_iSup, ENNReal.sub_iInf]
  simp_rw [hiter]

/-! ### Chains with a terminal leaf at every level -/

section Leaves

/-- **The chain with leaves**: rules `R_n = inl n` and leaves `T_n = inr n`; a production `p` of
`R_n` references `R_{n+1}` exactly `k n p` times and `T_n` exactly `l n p` times; the productions
`L n` of `T_n` are all terminal. -/
abbrev chainWithLeaves (P L : ℕ → Type u) [∀ n, Countable (P n)]
    [∀ n, Nonempty (P n)] [∀ n, Countable (L n)] [∀ n, Nonempty (L n)] (k l : ∀ n, P n → ℕ) :
    CountableSkeleton (ℕ ⊕ ℕ) where
  Production R := Sum.rec (motive := fun _ => Type u) P L R
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult R := match R with
    | .inl n => fun p => Finsupp.single (.inl (n + 1)) (k n p) + Finsupp.single (.inr n) (l n p)
    | .inr _ => fun _ => 0

variable {L : ℕ → Type u} [∀ n, Countable (L n)] [∀ n, Nonempty (L n)] {l : ∀ n, P n → ℕ}

/-- A series against the references of a production of `R_n` in the chain with leaves reads two
terms, at `R_{n+1}` and at `T_n`. -/
theorem chainWithLeaves_tsum_mult_mul {n : ℕ} (p : P n) (y : ℕ ⊕ ℕ → ℝ≥0∞) :
    ∑' S, ((chainWithLeaves P L k l).mult (.inl n) p S : ℝ≥0∞) * y S =
      k n p * y (.inl (n + 1)) + l n p * y (.inr n) := by
  simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finsupp.single_apply]
  rw [ENNReal.tsum_add]
  congr 1
  · rw [tsum_eq_single (Sum.inl (n + 1)) fun S hS => by simp [Ne.symm hS]]
    simp
  · rw [tsum_eq_single (Sum.inr n) fun S hS => by simp [Ne.symm hS]]
    simp

/-- The production charge at `x` of a production of `R_n`: `γ(p) + k n p·x(R_{n+1}) + l n
p·x(T_n)`. -/
theorem chainWithLeaves_prodCharge_inl (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (x : ℕ ⊕ ℕ → ℝ≥0∞) {n : ℕ} (p : P n) :
    (chainWithLeaves P L k l).prodCharge γ x (R := .inl n) p =
      γ (.inl n) p + (k n p * x (.inl (n + 1)) + l n p * x (.inr n)) := by
  rw [prodCharge_eq_tsum, chainWithLeaves_tsum_mult_mul]

/-- The productions of a leaf are terminal: their production charge is their charge. -/
theorem chainWithLeaves_prodCharge_inr (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (x : ℕ ⊕ ℕ → ℝ≥0∞) {n : ℕ} (p : L n) :
    (chainWithLeaves P L k l).prodCharge γ x (R := .inr n) p = γ (.inr n) p := by
  simp [prodCharge]

/-- **A leaf is priced at its rule floor** at every vector:
`Φ_m(x)(T_n) = (Σ_p m_p/γ(p))⁻¹`. -/
theorem chainWithLeaves_chargedPhiAtShares_inr
    (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (m : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (x : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    (chainWithLeaves P L k l).chargedPhiAtShares γ m x (.inr n) =
      (∑' p : L n, m (.inr n) p / (γ (.inr n) p : ℝ≥0∞))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  simp only [chainWithLeaves_prodCharge_inr]

/-- **The charged operator at `R_n`** reads `x(R_{n+1})` and `x(T_n)`. -/
theorem chainWithLeaves_chargedPhiAtShares_inl
    (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (m : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (x : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    (chainWithLeaves P L k l).chargedPhiAtShares γ m x (.inl n) =
      (∑' p : P n, m (.inl n) p /
        (γ (.inl n) p + (k n p * x (.inl (n + 1)) + l n p * x (.inr n))))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  simp only [chainWithLeaves_prodCharge_inl]

/-- **The mean matrix at `R_n`** acting on a vector:
`(M y)(R_n) = (Σ_p Q(p|R_n)·k n p)·y(R_{n+1}) + (Σ_p Q(p|R_n)·l n p)·y(T_n)`. -/
theorem chainWithLeaves_meanMatrix_smul_inl
    (Q : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (y : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    ((chainWithLeaves P L k l).meanMatrix Q • y) (.inl n) =
      (∑' p : P n, Q (.inl n) p * k n p) * y (.inl (n + 1)) +
        (∑' p : P n, Q (.inl n) p * l n p) * y (.inr n) := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_tsum_mul_assoc]
  rw [tsum_congr fun p => congrArg (Q (.inl n) p * ·)
    (chainWithLeaves_tsum_mult_mul (L := L) (k := k) (l := l) p y)]
  simp only [mul_add, ENNReal.tsum_add, ← mul_assoc, ENNReal.tsum_mul_right]

/-- The mean matrix vanishes at a leaf. -/
theorem chainWithLeaves_meanMatrix_smul_inr
    (Q : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (y : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    ((chainWithLeaves P L k l).meanMatrix Q • y) (.inr n) = 0 := by
  simp [NonnegKernel.smul_apply, meanMatrix_apply]

/-- **The expected charge at a leaf** is its charge per node. -/
theorem chainWithLeaves_expectedCharge_inr
    (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (Q : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (n : ℕ) :
    (chainWithLeaves P L k l).expectedCharge γ Q (.inr n) =
      (chainWithLeaves P L k l).chargePerNode γ Q (.inr n) := by
  conv_lhs => rw [expectedCharge, NonnegKernel.potential_eq]
  rw [Pi.add_apply, chainWithLeaves_meanMatrix_smul_inr, add_zero]

/-- **The expected charge along a chain with leaves solves the forward recurrence**
`Γ̄(R_n) = d(R_n) + mk_n·Γ̄(R_{n+1}) + ml_n·d(T_n)`. -/
theorem chainWithLeaves_expectedCharge_inl
    (γ : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0)
    (Q : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (n : ℕ) :
    (chainWithLeaves P L k l).expectedCharge γ Q (.inl n) =
      (chainWithLeaves P L k l).chargePerNode γ Q (.inl n) +
        ((∑' p : P n, Q (.inl n) p * k n p) *
            (chainWithLeaves P L k l).expectedCharge γ Q (.inl (n + 1)) +
          (∑' p : P n, Q (.inl n) p * l n p) *
            (chainWithLeaves P L k l).chargePerNode γ Q (.inr n)) := by
  conv_lhs => rw [expectedCharge, NonnegKernel.potential_eq]
  rw [Pi.add_apply, chainWithLeaves_meanMatrix_smul_inl, ← expectedCharge,
    chainWithLeaves_expectedCharge_inr]

/-- **The tree system at `R_n`**: `T_Q(s)(R_n) = Σ_p Q(p|R_n)·s(R_{n+1})^{k n p}·s(T_n)^{l n p}`. -/
theorem chainWithLeaves_generatingMap_inl
    (Q : ∀ R, (chainWithLeaves P L k l).Production R → ℝ≥0∞) (s : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    (chainWithLeaves P L k l).generatingMap Q s (.inl n) =
      ∑' p : P n, Q (.inl n) p * (s (.inl (n + 1)) ^ k n p * s (.inr n) ^ l n p) := by
  rw [generatingMap_apply]
  refine tsum_congr fun p => ?_
  change Q (.inl n) p * (Finsupp.single (Sum.inl (n + 1)) (k n p) +
    Finsupp.single (Sum.inr n) (l n p)).prod (fun S j => s S ^ j) = _
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _),
    Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _)]

/-- **A leaf finishes**: the finishing probabilities of a law are `1` at every leaf. -/
theorem chainWithLeaves_extinctionVector_inr (Q : (chainWithLeaves P L k l).ProperLaw) (n : ℕ) :
    (chainWithLeaves P L k l).extinctionVector Q.rows (.inr n) = 1 := by
  rw [← generatingMap_extinctionVector, generatingMap_apply]
  simp

end Leaves

end CountableSkeleton

end PricedGrammars

end
