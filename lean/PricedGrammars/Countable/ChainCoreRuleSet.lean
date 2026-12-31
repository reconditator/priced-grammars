/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.CoreRuleSetProfile
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.CoreRuleSetMeans

/-!
# Inlining onto a set no production references, and the paths of a pass/stop chain

When no production references a rule of `V₀` (the start rule `R_0` of a chain is such a set),
cutting the references into `V₀` cuts nothing: the killed region has the references of the grammar,
a block at `R` is a finite derivation from `R`, with the same mass under every row function and the
same accumulated charge, and with no core-rule leaf. So the row mass at `V₀` is the tree total,
and the mean matrix is its own taboo kernel at `V₀`.

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (the chain with `Bool` productions, `false` the
terminal `a` and `true` the single reference to the next rule) the finite derivations from `R_n`
are the paths `t_j`: `j` passes, then `a`. So the blocks at the core rule set `{R_0}` are the paths,
`Q^{V₀}(t_j) = Π_{i<j} Q(pass|R_i)·Q(a|R_j)`, the accumulated charge of `t_j` is the sum of the
charges along it, it has no references, and its reduced profile is `P^{V₀}(t_j)·Γ(t_j)/x(R_0)`.

## Main definitions

* `CountableSkeleton.derivationToBlock`, `CountableSkeleton.blockToDerivation`,
  `CountableSkeleton.derivationEquivBlock` — when no production references `V₀`, the derivations
  from `R` and the blocks at `R` correspond.
* `CountableSkeleton.passStopPath` — the path `t_j` from `R_n` of the pass/stop chain.
* `CountableSkeleton.passStopPathEquiv` — the paths are all the derivations from `R_n`.
* `CountableSkeleton.passStopBlockEquiv` — the paths are all the blocks at `{R_0}`.

## Main results

* `CountableSkeleton.derivMass_derivationToBlock`,
  `CountableSkeleton.accumulatedCharge_derivationToBlock`,
  `CountableSkeleton.blockMult_eq_zero_of_mult_eq_zero` — no production references `V₀`: the
  correspondence keeps the mass and the accumulated charge, and every block has no references.
* `CountableSkeleton.rowMass_eq_extinctionVector_of_mult_eq_zero`,
  `CountableSkeleton.taboo_meanMatrix_eq_of_mult_eq_zero` — no production references `V₀`: the row
  mass at `V₀` is the tree total, and the taboo kernel at `V₀` is the mean matrix.
* `CountableSkeleton.meanMatrix_inlineOnto_eq_zero_of_mult_eq_zero`,
  `CountableSkeleton.expectedCharge_inlineOnto_of_mult_eq_zero` — no production references `V₀`:
  the inlined grammar has no references, and its expected charge is its charge per node.
* `CountableSkeleton.chain_mult_apply_zero` — no production of a chain references `R_0`.
* `CountableSkeleton.derivMass_passStopPath`, `CountableSkeleton.accumulatedCharge_passStopPath`
  — the mass and the accumulated charge of a path of the pass/stop chain;
  `CountableSkeleton.height_passStopPath` — its height is `j + 1`.
* `CountableSkeleton.blockLaw_passStopBlockEquiv`,
  `CountableSkeleton.inlineOntoCharge_passStopBlockEquiv`,
  `CountableSkeleton.blockMult_passStopBlockEquiv`,
  `CountableSkeleton.reducedProfile_passStopBlockEquiv` — the block law, the accumulated charge, the
  references and the reduced profile of the block `t_j` at `{R_0}`, at any charge, row function,
  shares and vector.
* `CountableSkeleton.coreShareScale_eq_tsum_passStopBlockEquiv`,
  `CountableSkeleton.coreShareScale_eq_add_tsum_passStopBlockEquiv` — the core rule's share scale
  at `R_0` is the sum of the reduced profile over the paths, split into the terminal block and the
  blocks rooted at the passing production.
* `CountableSkeleton.chainMean_passStop`, `CountableSkeleton.passStop_rows_true_pos` — on the
  pass/stop chain the mean at a rule is the pass entry; at a strictly positive law the pass
  entries are positive and finite.
* `CountableSkeleton.tsum_prod_passStop_mul_stop` — the stopping masses of a law telescope to its
  pass products, when these have a finite sum.

## Modeling decisions

* **No new skeleton.** The pass/stop chain is `CountableSkeleton.passStop`, the chain builder at
  `Bool` productions with `b.toNat` references; a path is a derivation of it and a block is the
  matching derivation of its killed region at `{R_0}`.
* **Unreferenced sets.** The hypothesis "no production references `V₀`" is stated per production,
  `∀ R p, ∀ S ∈ V₀, G.mult R p S = 0`; the chain's start rule satisfies it at every chain.

## Scope

Only sets of rules referenced by no production are treated in general; at such a set inlining is
vacuous, and nothing here concerns a core rule set that is re-entered. The paths are built for the
pass/stop chain with one reference per passing production; chains with several productions or
several references per level are not enumerated here.

## Tags

countable skeleton, core rule set, killed region, block, chain grammar, pass/stop chain, path
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### A set of rules no production references -/

section Unreferenced

variable {V : Type*} {G : CountableSkeleton V} {V₀ : Set V}

/-- When no production references `V₀`, the killed region at `V₀` has the references of the
grammar. -/
theorem killedRegion_mult_eq_of_mult_eq_zero (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀,
    G.mult R p S = 0) (R : V) (p : G.Production R) :
    (G.killedRegion V₀).mult R p = G.mult R p := by
  classical
  ext S
  rw [killedRegion_mult_apply]
  split_ifs with h
  · exact (hV R p S h).symm
  · rfl

/-- **A derivation read as a block**, when no production references `V₀`: the same productions at
the same nodes. -/
def derivationToBlock (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0) :
    ∀ {R : V}, G.Derivation R → G.Block V₀ R
  | _, .node p ch => .node p fun S i => derivationToBlock hV
      (ch S (Fin.cast (congrArg (· S) (killedRegion_mult_eq_of_mult_eq_zero hV _ p)) i))

/-- **A block read as a derivation**, when no production references `V₀`: the same productions at
the same nodes. -/
def blockToDerivation (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0) :
    ∀ {R : V}, G.Block V₀ R → G.Derivation R
  | _, .node p ch => .node p fun S i => blockToDerivation hV
      (ch S (Fin.cast (congrArg (· S) (killedRegion_mult_eq_of_mult_eq_zero hV _ p)).symm i))

/-- **The blocks at a set no production references are the derivations.** -/
def derivationEquivBlock (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0) (R : V) :
    G.Derivation R ≃ G.Block V₀ R where
  toFun := derivationToBlock hV
  invFun := blockToDerivation hV
  left_inv τ := by
    induction τ with
    | node p ch ih =>
      simp only [derivationToBlock, blockToDerivation, ih, Fin.cast_cast, Fin.cast_eq_self]
  right_inv τ := by
    induction τ with
    | node p ch ih =>
      simp only [derivationToBlock, blockToDerivation, ih, Fin.cast_cast, Fin.cast_eq_self]

/-- **The correspondence of derivations and blocks keeps the mass** under every row function, at a
set `V₀` that no production references. -/
theorem derivMass_derivationToBlock (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    (G.killedRegion V₀).derivMass Q (derivationToBlock hV τ) = G.derivMass Q τ := by
  induction τ with
  | node p ch ih =>
    rw [derivationToBlock, derivMass_node, derivMass_node]
    simp only [ih]
    congr 1
    refine prod_congr (congrArg Finsupp.support (killedRegion_mult_eq_of_mult_eq_zero hV _ p))
      fun S _ => ?_
    exact Fin.prod_congr' (fun i => G.derivMass Q (ch S i)) _

/-- **The correspondence keeps the accumulated charge.** -/
theorem accumulatedCharge_derivationToBlock
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (τ : G.Derivation R) :
    Derivation.accumulatedCharge (G := G.killedRegion V₀) γ (derivationToBlock hV τ) =
      τ.accumulatedCharge γ := by
  induction τ with
  | node p ch ih =>
    rw [derivationToBlock, Derivation.accumulatedCharge_node, Derivation.accumulatedCharge_node]
    simp only [ih]
    congr 1
    refine sum_congr (congrArg Finsupp.support (killedRegion_mult_eq_of_mult_eq_zero hV _ p))
      fun S _ => ?_
    exact Fin.sum_congr' (fun i => (ch S i).accumulatedCharge γ) _

/-- **A block at a set no production references has no core-rule leaf.** -/
theorem blockMult_eq_zero_of_mult_eq_zero
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0) {R : V} (blk : G.Block V₀ R) :
    G.blockMult V₀ blk = 0 := by
  classical
  induction blk with
  | node p ch ih =>
    rw [blockMult_node]
    simp only [ih, sum_const_zero, add_zero]
    ext S
    rw [Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with h
    · exact hV _ p S h
    · rfl

/-- **The row mass at a set no production references is the tree total.** -/
theorem rowMass_eq_extinctionVector_of_mult_eq_zero
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) : G.rowMass Q V₀ = G.extinctionVector Q := by
  funext R
  rw [rowMass, ← tsum_derivMass Q R, ← (derivationEquivBlock hV R).tsum_eq]
  exact tsum_congr fun τ => derivMass_derivationToBlock hV Q τ

/-- **The taboo kernel at a set no production references is the mean matrix.** -/
theorem taboo_meanMatrix_eq_of_mult_eq_zero
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) : (G.meanMatrix Q).taboo V₀ = G.meanMatrix Q := by
  rw [← meanMatrix_killedRegion]
  ext R S
  rw [meanMatrix_apply, meanMatrix_apply]
  exact tsum_congr fun p => congrArg (fun c : V →₀ ℕ => Q R p * (c S : ℝ≥0∞))
    (killedRegion_mult_eq_of_mult_eq_zero hV R p)

/-- **The inlined grammar at a set no production references has no references**: its mean matrix is
zero under every row function. -/
theorem meanMatrix_inlineOnto_eq_zero_of_mult_eq_zero
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (Q : ∀ R : V₀, G.Block V₀ R → ℝ≥0∞) :
    (G.inlineOnto V₀ hne).meanMatrix Q = 0 := by
  ext R S
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.mpr fun blk => ?_
  rw [inlineOnto_mult_apply, blockMult_eq_zero_of_mult_eq_zero hV, Finsupp.zero_apply,
    Nat.cast_zero, mul_zero]

/-- **The expected charge on the inlined grammar at a set no production references is the charge per
node**: `Γ̄^{γ'}_{Q'}(R) = Σ_blk Q'(blk)·γ'(blk)`, at every charge `γ'` and row function `Q'` of the
inlined grammar. -/
theorem expectedCharge_inlineOnto_of_mult_eq_zero
    (hV : ∀ R (p : G.Production R), ∀ S ∈ V₀, G.mult R p S = 0)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (γ' : ∀ R : V₀, G.Block V₀ R → ℝ≥0)
    (Q : ∀ R : V₀, G.Block V₀ R → ℝ≥0∞) :
    (G.inlineOnto V₀ hne).expectedCharge γ' Q = (G.inlineOnto V₀ hne).chargePerNode γ' Q := by
  rw [expectedCharge, NonnegKernel.potential_eq, meanMatrix_inlineOnto_eq_zero_of_mult_eq_zero
    hV hne Q]
  funext R
  simp

end Unreferenced

/-! ### Chains: the start rule is referenced by no production -/

/-- **No production of a chain references `R_0`.** -/
theorem chain_mult_apply_zero {P : ℕ → Type*} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)]
    (k : ∀ n, P n → ℕ) (n : ℕ) (p : P n) : (chain P k).mult n p 0 = 0 := by
  rw [chain_mult_apply, if_neg (Nat.succ_ne_zero n).symm]

/-- The start rule of a chain, as an unreferenced set. -/
theorem chain_mult_eq_zero_of_mem {P : ℕ → Type*} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)]
    (k : ∀ n, P n → ℕ) (n : ℕ) (p : P n) : ∀ S ∈ ({0} : Set ℕ), (chain P k).mult n p S = 0 :=
  fun S hS => by
    rw [Set.mem_singleton_iff.mp hS]
    exact chain_mult_apply_zero k n p

/-! ### The paths of the pass/stop chain -/

/-- **The path `t_j` from `R_n`** of the pass/stop chain: `j` passes, then the terminal `a`. -/
def passStopPath : (n : ℕ) → ℕ → passStop.Derivation n
  | _, 0 => .node false fun S i => absurd i.2 (by simp)
  | n, j + 1 => .node true fun S i =>
      if h : S = n + 1 then h ▸ passStopPath (n + 1) j
      else absurd i.2 (by simp [h])

/-- The path `t_j` has height `j + 1`. -/
theorem height_passStopPath (n j : ℕ) : (passStopPath n j).height = j + 1 := by
  induction j generalizing n with
  | zero => simp [passStopPath, Derivation.height_node]
  | succ j ih =>
    rw [passStopPath, Derivation.height_node]
    simp only [Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
      Fin.is_lt, sup_singleton, ↓reduceDIte, Nat.add_right_cancel_iff, ih]
    exact Finset.sup_const ⟨⟨0, by simp⟩, Finset.mem_univ _⟩ _

/-- **The paths are all the derivations** from `R_n` of the pass/stop chain: `t_j` for `j ≥ 0`,
with inverse the height minus one. -/
def passStopPathEquiv (n : ℕ) : ℕ ≃ passStop.Derivation n where
  toFun := passStopPath n
  invFun τ := τ.height - 1
  left_inv j := by simp [height_passStopPath]
  right_inv τ := by
    induction τ with
    | @node R p ch ih =>
      cases p
      · have h1 :
            (Derivation.node (G := passStop) false ch).height = 1 :=
          by simp [Derivation.height_node]
        simp only [h1]
        change Derivation.node (G := passStop) false _ = Derivation.node false ch
        congr 1
        funext S i
        exact absurd i.2 (by simp)
      · have hs : ∀ i : Fin (passStop.mult R true (R + 1)),
            i = ⟨0, by simp⟩ := fun i => Fin.ext (by have := i.2; simp at this; omega)
        have h1 :
            (Derivation.node (G := passStop) true ch).height =
              (ch (R + 1) ⟨0, by simp⟩).height + 1 := by
          rw [Derivation.height_node]
          simp only [Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
            sup_singleton, Nat.add_right_cancel_iff]
          exact le_antisymm (Finset.sup_le fun i _ => by rw [hs i])
            (Finset.le_sup (f := fun i => (ch (R + 1) i).height) (Finset.mem_univ _))
        simp only [h1, Nat.add_sub_cancel]
        rw [← Nat.sub_add_cancel (Derivation.one_le_height (ch (R + 1) ⟨0, by simp⟩)),
          passStopPath]
        congr 1
        funext S i
        by_cases h : S = R + 1
        · subst h
          rw [dif_pos rfl, ← hs i]
          exact ih (R + 1) i
        · exact absurd i.2 (by simp [h])

/-- **The mass of the path `t_j` from `R_n`** of the pass/stop chain under a row function `Q`:
`Π_{i<j} Q(pass|R_{n+i})·Q(a|R_{n+j})`. -/
theorem derivMass_passStopPath (Q : ∀ n, passStop.Production n → ℝ≥0∞) (n j : ℕ) :
    passStop.derivMass Q (passStopPath n j) =
      (∏ i ∈ range j, Q (n + i) true) * Q (n + j) false := by
  induction j generalizing n with
  | zero => simp [passStopPath, derivMass_node]
  | succ j ih =>
    rw [passStopPath, derivMass_node]
    simp only [Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
      Fin.is_lt, prod_singleton, ↓reduceDIte, prod_const, card_univ,
      Finsupp.single_eq_same, Fintype.card_unique, pow_one, ih, prod_range_succ']
    have hp : ∏ i ∈ range j, Q (n + 1 + i) true = ∏ k ∈ range j, Q (n + (k + 1)) true :=
      prod_congr rfl fun k _ => by rw [show n + 1 + k = n + (k + 1) by omega]
    rw [show n + 1 + j = n + (j + 1) by omega, hp, Nat.add_zero n]
    ring

/-- **The accumulated charge of the path `t_j` from `R_n`** of the pass/stop chain:
`Σ_{i<j} γ(pass at R_{n+i}) + γ(a at R_{n+j})`. -/
theorem accumulatedCharge_passStopPath
    (γ : ∀ n, passStop.Production n → ℝ≥0) (n j : ℕ) :
    (passStopPath n j).accumulatedCharge γ =
      ∑ i ∈ range j, (γ (n + i) true : ℝ≥0∞) + γ (n + j) false := by
  induction j generalizing n with
  | zero => simp [passStopPath, Derivation.accumulatedCharge_node]
  | succ j ih =>
    rw [passStopPath, Derivation.accumulatedCharge_node]
    simp only [Bool.toNat_true, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
      Fin.is_lt, sum_singleton, ↓reduceDIte, sum_const, card_univ,
      Finsupp.single_eq_same, Fintype.card_unique, one_smul, ih, sum_range_succ']
    have hp : ∑ i ∈ range j, (γ (n + 1 + i) true : ℝ≥0∞) =
        ∑ k ∈ range j, (γ (n + (k + 1)) true : ℝ≥0∞) :=
      sum_congr rfl fun k _ => by rw [show n + 1 + k = n + (k + 1) by omega]
    rw [show n + 1 + j = n + (j + 1) by omega, hp, Nat.add_zero n]
    ring

/-! ### The blocks of the pass/stop chain at `{R_0}` -/

/-- **The blocks at `{R_0}` are the paths**: the block `t_j` at `R_n` is the path `t_j` read in
the killed region at `{R_0}`, which cuts nothing. -/
def passStopBlockEquiv (n : ℕ) :
    ℕ ≃ passStop.Block {0} n :=
  (passStopPathEquiv n).trans
    (derivationEquivBlock (fun R p => chain_mult_eq_zero_of_mem _ R p) n)

/-- **The block law of the block `t_j`** at `R_n` of the pass/stop chain:
`Π_{i<j} Q(pass|R_{n+i})·Q(a|R_{n+j})`. -/
theorem blockLaw_passStopBlockEquiv
    (Q : ∀ n, passStop.Production n → ℝ≥0∞) (n j : ℕ) :
    passStop.blockLaw Q {0} n (passStopBlockEquiv n j) =
      (∏ i ∈ range j, Q (n + i) true) * Q (n + j) false := by
  rw [blockLaw, passStopBlockEquiv, Equiv.trans_apply]
  exact (derivMass_derivationToBlock _ Q _).trans (derivMass_passStopPath Q n j)

/-- **The accumulated charge of the block `t_j`** at `R_0` of the pass/stop chain: the charges along
the path. -/
theorem inlineOntoCharge_passStopBlockEquiv
    (γ : ∀ n, passStop.Production n → ℝ≥0) (j : ℕ) :
    (passStop.inlineOntoCharge γ {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 j) : ℝ≥0∞) =
      ∑ i ∈ range j, (γ i true : ℝ≥0∞) + γ j false := by
  rw [coe_inlineOntoCharge, passStopBlockEquiv, Equiv.trans_apply]
  refine (accumulatedCharge_derivationToBlock _ γ _).trans ?_
  have h := accumulatedCharge_passStopPath γ 0 j
  rw [sum_congr rfl fun i _ => by rw [Nat.zero_add], Nat.zero_add] at h
  exact h

/-- **A block at `{R_0}` of the pass/stop chain has no core-rule leaf.** -/
theorem blockMult_passStopBlockEquiv (n j : ℕ) :
    passStop.blockMult {0} (passStopBlockEquiv n j) = 0 :=
  blockMult_eq_zero_of_mult_eq_zero (fun R p => chain_mult_eq_zero_of_mem _ R p) _

/-- **The reduced profile of the block `t_j`** at `R_0` of the pass/stop chain, at a charge `γ`,
shares `m` and a vector `x`, with `P = P_x` the pricing output: `P^{V₀}(t_j)·Γ(t_j)/x(R_0)` with
`P^{V₀}(t_j) = Π_{i<j} P(pass|R_i)·P(a|R_j)` and `Γ(t_j)` the charges along the path. -/
theorem reducedProfile_passStopBlockEquiv
    (γ : ∀ n, passStop.Production n → ℝ≥0)
    (m : ∀ n, passStop.Production n → ℝ≥0∞) (x : ℕ → ℝ≥0∞)
    (j : ℕ) :
    passStop.reducedProfile γ m x {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 j) =
      (∏ i ∈ range j, passStop.pricingOutput γ m x i true) *
        passStop.pricingOutput γ m x j false *
        (∑ i ∈ range j, (γ i true : ℝ≥0∞) + γ j false) / x 0 := by
  rw [reducedProfile, inlineOntoCharge_passStopBlockEquiv, blockMult_passStopBlockEquiv]
  have hb := blockLaw_passStopBlockEquiv
    (passStop.pricingOutput γ m x) 0 j
  rw [prod_congr rfl fun i _ => by rw [Nat.zero_add], Nat.zero_add] at hb
  change _ * _ / _ = _
  rw [hb]
  simp

/-- **The core rule's share scale at `R_0`** of the pass/stop chain is the sum of the reduced
profile over the paths. -/
theorem coreShareScale_eq_tsum_passStopBlockEquiv
    (γ : ∀ n, passStop.Production n → ℝ≥0)
    (m : ∀ n, passStop.Production n → ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    passStop.coreShareScale γ m x {0} ⟨0, Set.mem_singleton 0⟩ =
      ∑' j, passStop.reducedProfile γ m x {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 j) :=
  ((passStopBlockEquiv 0).tsum_eq _).symm

/-- **The core rule's share scale at `R_0` of the pass/stop chain, split at the root**: the terminal
block `t_0` and the blocks `t_{j+1}` rooted at the passing production. -/
theorem coreShareScale_eq_add_tsum_passStopBlockEquiv
    (γ : ∀ n, passStop.Production n → ℝ≥0)
    (m : ∀ n, passStop.Production n → ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    passStop.coreShareScale γ m x {0} ⟨0, Set.mem_singleton 0⟩ = passStop.reducedProfile γ m x {0}
          ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 0) +
        ∑' j, passStop.reducedProfile γ m x {0}
          ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 (j + 1)) := by
  rw [coreShareScale_eq_tsum_passStopBlockEquiv]
  exact tsum_eq_zero_add' ENNReal.summable

/-- The mean of the pass/stop chain at a rule is the pass entry. -/
theorem chainMean_passStop
    (Q : ∀ n, passStop.Production n → ℝ≥0∞) (n : ℕ) :
    chainMean (fun _ b => b.toNat) Q n = Q n true := by
  change ∑' b : Bool, Q n b * (b.toNat : ℝ≥0∞) = _
  rw [tsum_bool]
  simp

/-- The pass entries of a strictly positive law on the pass/stop chain are positive and finite. -/
theorem passStop_rows_true_pos {Q : passStop.ProperLaw}
    (hQ : IsPositiveLaw Q) (n : ℕ) : Q.rows n true ≠ 0 ∧ Q.rows n true ≠ ⊤ :=
  ⟨(hQ n true).ne', ne_top_of_le_ne_top ENNReal.one_ne_top
    (Q.tsum_rows n ▸ ENNReal.le_tsum true)⟩

/-- **The stopping masses of a law on the pass/stop chain telescope**: if the pass products
`T_j = Π_{i<j} Q(pass|R_i)` have a finite sum, then `Σ_i T_{j+i}·Q(stop|R_{j+i}) = T_j`. -/
theorem tsum_prod_passStop_mul_stop (Q : passStop.ProperLaw)
    (hT : ∑' j, ∏ i ∈ range j, Q.rows i true ≠ ⊤) (j : ℕ) :
    ∑' i, (∏ l ∈ range (j + i), Q.rows l true) * Q.rows (j + i) false =
      ∏ l ∈ range j, Q.rows l true := by
  set T : ℕ → ℝ≥0∞ := fun j => ∏ l ∈ range j, Q.rows l true with hTdef
  have hrow : ∀ n, Q.rows n true + Q.rows n false = 1 := fun n => by
    rw [← Q.tsum_rows n, tsum_bool, add_comm]
  have hstep : ∀ n, T n * Q.rows n false + T (n + 1) = T n := fun n => by
    simp only [hTdef, prod_range_succ]
    rw [← mul_add, add_comm, hrow, mul_one]
  have hpart : ∀ N, ∑ i ∈ range N, T (j + i) * Q.rows (j + i) false + T (j + N) = T j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_assoc, show j + (N + 1) = j + N + 1 by omega, hstep, ih]
  have hlim : Filter.Tendsto (fun N => T (j + N)) Filter.atTop (nhds 0) :=
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT).comp (Filter.tendsto_atTop_atTop_of_monotone
      (fun a b h => by omega) fun b => ⟨b, by omega⟩)
  change ∑' i, T (j + i) * Q.rows (j + i) false = T j
  refine le_antisymm (ENNReal.tsum_le_of_sum_range_le fun N => ?_) ?_
  · rw [← hpart N]
    exact le_self_add
  · have h2 : Filter.Tendsto (fun N => ∑' i, T (j + i) * Q.rows (j + i) false + T (j + N))
        Filter.atTop (nhds (∑' i, T (j + i) * Q.rows (j + i) false + 0)) :=
      tendsto_const_nhds.add hlim
    rw [add_zero] at h2
    refine ge_of_tendsto h2 (Filter.Eventually.of_forall fun N => ?_)
    rw [← hpart N]
    gcongr
    exact ENNReal.sum_le_tsum _

end CountableSkeleton

end PricedGrammars

end
