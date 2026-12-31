/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Skeleton.TruncatedDerivation
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar

/-!
# Kesten's tree on the grammar, cut at a finite depth

Cut a derivation at depth `k`: the nodes above depth `k` keep their productions and the nodes at
depth `k` are bare rule labels. At a proper law `Q` with irreducible critical mean matrix and a
branching production, given that a derivation from `R` has a node at depth `n`, the law of the
derivation cut at depth `k` converges as `n → ∞`, at every cut derivation and in total variation.
The limit gives a cut derivation `c` its probability under `Q` times `⟨j, v⟩ / v_R`, where `j`
counts the labels of `c` at depth `k` by rule and `v > 0` is the right fixed vector of the mean
matrix. This limit is the law of the size-biased tree cut at depth `k`: a distinguished line starts
at the root; a node `R` on it draws its production `p` and the child the line goes to, a reference
to `S`, with probability `Q(p|R) v_S / v_R`; the nodes off the line draw their productions from `Q`.

## Main definitions

* `Skeleton.CutDerivation.prob`, `Skeleton.CutDerivation.bottomCensus` — the product of the
  probabilities of the productions of a cut derivation, and the number of its labels at the cut,
  by rule.
* `Skeleton.CutDerivation.Line`, `Skeleton.CutDerivation.lineProb` — a line of descent from the
  root of a cut derivation to a label at the cut, and the probability the size-biased tree gives
  to a cut derivation with its distinguished line.

## Main results

* `Skeleton.tsum_ite_cutAtHeight_mul_prod_pow` — for every proper law: the generating function of
  the depth-`k + m` census over the derivations whose cut at height `k` is `c`.
* `Skeleton.tsum_ite_cutAtHeight_eq_prob` — when the derivations from every rule carry total mass
  one, the derivations whose cut is `c` carry the mass `c.prob Q`.
* `Skeleton.CutDerivation.lineProb_eq`, `Skeleton.CutDerivation.sum_lineProb` — for `v > 0`, the
  distinguished line's probability is `v` at the rule where the line ends times `c.prob Q / v_R`;
  summed over the lines of `c` it is `⟨c.bottomCensus, v⟩ · c.prob Q / v_R`.
* `Skeleton.hasSum_sum_lineProb` — for `M_Q v = v`, `v > 0`, and derivations of total mass one from
  every rule: these probabilities, over all cut derivations and their lines, sum to one.
* `Skeleton.tendsto_cond_cutAtHeight_critical` — **Kesten's limit for the cut derivation**, at every
  cut derivation and in total variation.

## Modeling decisions

* **The cut** of a derivation is `Skeleton.Derivation.cutAtHeight`, a `Skeleton.CutDerivation`.
* **The law is read, not formed.** Every probability is a mass of the caller's rows law
  `Skeleton.rowsLaw Q hQ`, read in `ℝ` through `ENNReal.toReal`; conditional probabilities are
  ratios of masses.
* **The tree limit from the census limit.** Given the cut derivation, the event "a node at depth
  `n`" depends on its labels at the cut only, so the limit at a cut derivation is the limit of
  `Skeleton.tendsto_cond_derivCensus_eq_critical` at its census, in proportion to its share of the
  census's mass.

## Scope

* Irreducible critical laws with a branching production. The size-biased tree is given by its law
  cut at every finite depth, with its distinguished line; no measure on infinite trees is formed.
* No rate of convergence is stated.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487.
* R. Lyons, R. Pemantle and Y. Peres, *Conceptual proofs of L log L criteria for mean behavior
  of branching processes*, Ann. Probab. 23 (1995), 1125–1138.
* T. Kurtz, R. Lyons, R. Pemantle and Y. Peres, *A conceptual proof of the Kesten–Stigum theorem
  for multi-type branching processes*, in Classical and Modern Branching Processes, 1997.

## Tags

Kesten's tree, size-biased tree, distinguished line, multitype branching process, critical
-/

@[expose] public section

open scoped ENNReal Matrix
open Filter Topology

namespace PricedGrammars.Skeleton

universe u

variable {V : Type u} [Fintype V] {G : Skeleton V}

namespace CutDerivation

/-- The probability of a cut derivation under the rows `Q`: the product of the probabilities of
its productions. -/
def prob (Q : G.ProdFun) : ∀ {k : ℕ} {R : V}, G.CutDerivation k R → ℝ
  | _, _, .pending => 1
  | _, R, .node p ch => Q R p * ∏ c : Σ S : V, Fin (G.mult R p S), prob Q (ch c.1 c.2)

/-- The probability of a cut derivation is nonnegative at nonnegative rows. -/
theorem prob_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {k : ℕ} {R : V}
    (c : G.CutDerivation k R) : 0 ≤ c.prob Q := by
  induction c with
  | pending => exact zero_le_one
  | node p ch ih => exact mul_nonneg (hQ _ p) (Finset.prod_nonneg fun c _ => ih c.1 c.2)

/-- **A line of descent** in a cut derivation: the choice of a child at every node from the root
down to a label at the cut. -/
def Line : ∀ {k : ℕ} {R : V}, G.CutDerivation k R → Type u
  | _, _, .pending => PUnit
  | _, R, .node p ch => Σ c : (Σ S : V, Fin (G.mult R p S)), Line (ch c.1 c.2)

/-- The lines of descent in a cut derivation are finitely many. -/
noncomputable instance instFintypeLine : ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R),
    Fintype (Line c)
  | _, _, .pending => inferInstanceAs (Fintype PUnit)
  | _, R, .node p ch =>
    letI : ∀ c : (Σ S : V, Fin (G.mult R p S)), Fintype (Line (ch c.1 c.2)) :=
      fun c => instFintypeLine (ch c.1 c.2)
    inferInstanceAs (Fintype (Σ c : (Σ S : V, Fin (G.mult R p S)), Line (ch c.1 c.2)))

/-- The rule of the label at which a line of descent ends. -/
def lineEnd : ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R), Line c → V
  | _, R, .pending, _ => R
  | _, _, .node _ ch, ℓ => lineEnd (ch ℓ.1.1 ℓ.1.2) ℓ.2

variable [DecidableEq V]

/-- The number of labels at the cut, by rule. -/
def bottomCensus : ∀ {k : ℕ} {R : V}, G.CutDerivation k R → V → ℕ
  | _, R, .pending => DerivationLaw.single R
  | _, R, .node p ch => ∑ c : Σ S : V, Fin (G.mult R p S), bottomCensus (ch c.1 c.2)

/-- **The probability of a cut derivation with its distinguished line in the size-biased tree** at
the rows `Q` and the vector `v`: a node `R` on the line draws the production `p` and the child the
line goes to, a reference to `S`, with probability `Q(p|R) v_S / v_R`; the subtrees off the line
have their probabilities under `Q`. JUNK VALUE: `v_S / v_R` is `0` where `v_R = 0`. -/
noncomputable def lineProb (Q : G.ProdFun) (v : V → ℝ) :
    ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R), Line c → ℝ
  | _, _, .pending, _ => 1
  | _, R, .node p ch, ℓ => Q R p * (v ℓ.1.1 / v R) * lineProb Q v (ch ℓ.1.1 ℓ.1.2) ℓ.2 *
      ∏ c ∈ Finset.univ.erase ℓ.1, prob Q (ch c.1 c.2)

/-- **The probability of a cut derivation with its line telescopes**: for `v > 0` it is the value of
`v` at the rule where the line ends, times the probability of the cut derivation under `Q`, over
`v` at the root. -/
theorem lineProb_eq (Q : G.ProdFun) {v : V → ℝ} (hv : ∀ R, 0 < v R) {k : ℕ} {R : V}
    (c : G.CutDerivation k R) (ℓ : Line c) :
    lineProb Q v c ℓ = v (lineEnd c ℓ) * c.prob Q / v R := by
  induction c with
  | @pending R =>
    change (1 : ℝ) = v R * 1 / v R
    rw [mul_one, div_self (hv R).ne']
  | @node k R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change Q R p * (v c.1 / v R) * lineProb Q v (ch c.1 c.2) ℓ *
      ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2) =
        v (lineEnd (ch c.1 c.2) ℓ) *
          (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) / v R
    rw [ih c.1 c.2 ℓ, ← Finset.mul_prod_erase Finset.univ
      (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
    have h1 := (hv R).ne'
    have h2 := (hv c.1).ne'
    field_simp

/-- The values of `v` at the ends of the lines of a cut derivation sum to `⟨j, v⟩`, `j` the number
of its labels at the cut by rule. -/
theorem sum_lineEnd (v : V → ℝ) {k : ℕ} {R : V} (c : G.CutDerivation k R) :
    ∑ ℓ : Line c, v (lineEnd c ℓ) = (fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v := by
  induction c with
  | @pending R =>
    change ∑ _ℓ : PUnit, v R = ∑ S, (DerivationLaw.single R S : ℝ) * v S
    rw [Finset.sum_eq_single R (fun S _ hS => by simp [DerivationLaw.single, hS]) (by simp)]
    simp [DerivationLaw.single]
  | @node k R p ch ih =>
    change ∑ ℓ : (Σ c : (Σ S : V, Fin (G.mult R p S)), Line (ch c.1 c.2)),
        v (lineEnd (ch ℓ.1.1 ℓ.1.2) ℓ.2) =
      ∑ S, (((∑ c : Σ S : V, Fin (G.mult R p S), bottomCensus (ch c.1 c.2)) S : ℕ) : ℝ) * v S
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

/-- **The law of the size-biased tree, its line forgotten**: for `v > 0`, the probabilities of a
cut derivation with each of its lines sum to `⟨j, v⟩ · c.prob Q / v_R`, `j` the number of its labels
at the cut by rule. -/
theorem sum_lineProb (Q : G.ProdFun) {v : V → ℝ} (hv : ∀ R, 0 < v R) {k : ℕ} {R : V}
    (c : G.CutDerivation k R) :
    ∑ ℓ : Line c, lineProb Q v c ℓ =
      ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q / v R := by
  simp only [lineProb_eq Q hv, ← Finset.sum_div, ← Finset.sum_mul, sum_lineEnd]

end CutDerivation

variable [DecidableEq V]

/-- The depth-`k` census of a derivation is read off its cut at height `k`. -/
theorem bottomCensus_cutAtHeight (k : ℕ) {R : V} (τ : G.Derivation R) :
    (τ.cutAtHeight k).bottomCensus = DerivationLaw.derivCensus τ k := by
  induction k generalizing R with
  | zero => exact (DerivationLaw.derivCensus_zero τ).symm
  | succ k ih =>
    cases τ with
    | node p ch =>
      rw [DerivationLaw.derivCensus_node_succ_eq_sum]
      exact Finset.sum_congr rfl fun c _ => ih (ch c.1 c.2)

open scoped Classical in
/-- **The generating function of a later generation, given the cut derivation.** For every proper
law, over the derivations from `R` whose cut at height `k` is `c`, the depth-`k + m` census has, at
the marks `t`, the generating function `c.prob Q · Π_S y_S ^ j_S`, with `j` the number of labels of
`c` at the cut by rule and `y` the `m`-th iterate of the tree operator from `t ⊙ q`, `q` the vector
of total masses: the subtrees at depth `k` are independent derivations of their rules. -/
theorem tsum_ite_cutAtHeight_mul_prod_pow {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (t : V → ℝ≥0∞)
    (m : ℕ) {k : ℕ} {R : V} (c : G.CutDerivation k R) :
    (∑' τ : G.Derivation R, if τ.cutAtHeight k = c then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
          ∏ S, t S ^ DerivationLaw.derivCensus τ (k + m) S else 0) =
      ENNReal.ofReal (c.prob Q) * ∏ S, (TreeSystem.treeStep
        (fun R p => (G.rowsLaw Q hQ).productionLaw R p))^[m]
          (t * DerivationLaw.mass (G.rowsLaw Q hQ)) S ^ c.bottomCensus S := by
  set L := G.rowsLaw Q hQ
  set y := (TreeSystem.treeStep (fun R p => L.productionLaw R p))^[m] (t * DerivationLaw.mass L)
  induction c with
  | @pending R =>
    have h1 : ∀ τ : G.Derivation R, τ.cutAtHeight 0 = .pending := fun τ => rfl
    change _ = ENNReal.ofReal 1 * ∏ S, y S ^ DerivationLaw.single R S
    simp only [h1, if_true, zero_add]
    rw [DerivationLaw.tsum_derivMass_mul_prod_pow_derivCensus, DerivationLaw.prod_pow_single,
      ENNReal.ofReal_one, one_mul]
  | @node k R p ch ih =>
    rw [show k + 1 + m = k + m + 1 by omega, DerivationLaw.tsum_derivation_offspring _
      (fun q x => if (CutDerivation.node q fun S i => (x ⟨S, i⟩).cutAtHeight k :
          G.CutDerivation (k + 1) R) = .node p ch then
        L.productionLaw R q * ∏ c, (DerivationLaw.derivMass L (x c) *
          ∏ S, t S ^ DerivationLaw.derivCensus (x c) (k + m) S) else 0)
      (fun q x => by
        rw [DerivationLaw.derivMass_node_mul_prod_pow_derivCensus]
        rfl),
      Finset.sum_eq_single p]
    · have hiff : ∀ x : (∀ c : (Σ S : V, Fin (G.mult R p S)), G.Derivation c.1),
          (CutDerivation.node p (fun S i => (x ⟨S, i⟩).cutAtHeight k) :
            G.CutDerivation (k + 1) R) = .node p ch ↔
            ∀ c ∈ Finset.univ, (x c).cutAtHeight k = ch c.1 c.2 := fun x => by
        constructor
        · intro h c _
          have h' := eq_of_heq (CutDerivation.node.inj h).2
          exact congrFun (congrFun h' c.1) c.2
        · intro h
          exact congrArg _ (funext fun S => funext fun i => h ⟨S, i⟩ (Finset.mem_univ _))
      simp only [hiff]
      have hprod : ∀ x : (∀ c : (Σ S : V, Fin (G.mult R p S)), G.Derivation c.1),
          (if ∀ c ∈ Finset.univ, (x c).cutAtHeight k = ch c.1 c.2 then
            L.productionLaw R p * ∏ c, (DerivationLaw.derivMass L (x c) *
              ∏ S, t S ^ DerivationLaw.derivCensus (x c) (k + m) S) else 0) =
          L.productionLaw R p * ∏ c, (if (x c).cutAtHeight k = ch c.1 c.2 then
            DerivationLaw.derivMass L (x c) *
              ∏ S, t S ^ DerivationLaw.derivCensus (x c) (k + m) S else 0) := fun x => by
        rw [Finset.prod_ite_zero, mul_ite, mul_zero]
        by_cases h : ∀ c ∈ Finset.univ, (x c).cutAtHeight k = ch c.1 c.2
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
      simp only [hprod]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod
        (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
        (fun c τ => if τ.cutAtHeight k = ch c.1 c.2 then DerivationLaw.derivMass L τ *
          ∏ S, t S ^ DerivationLaw.derivCensus τ (k + m) S else 0),
        Finset.prod_congr rfl fun c _ => ih c.1 c.2, Finset.prod_mul_distrib]
      change _ = ENNReal.ofReal (Q R p * ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob Q) *
        ∏ S, y S ^ (∑ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).bottomCensus) S
      rw [ENNReal.ofReal_mul (hQ.1 R p), ENNReal.ofReal_prod_of_nonneg fun c _ =>
        CutDerivation.prob_nonneg hQ.1 _, Finset.prod_comm, mul_assoc]
      simp only [Finset.sum_apply, Finset.prod_pow_eq_pow_sum]
      rfl
    · intro q _ hq
      refine ENNReal.tsum_eq_zero.2 fun x => if_neg fun h => hq (CutDerivation.node.inj h).1
    · exact fun h => absurd (Finset.mem_univ p) h

omit [DecidableEq V] in
open scoped Classical in
/-- **The mass of a cut derivation.** At proper rows whose derivations from every rule carry total
mass one, the derivations from `R` whose cut at height `k` is `c` carry the mass `c.prob Q`. -/
theorem tsum_ite_cutAtHeight_eq_prob {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {R : V}
    (c : G.CutDerivation k R) :
    (∑' τ : G.Derivation R, if τ.cutAtHeight k = c then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) = ENNReal.ofReal (c.prob Q) := by
  classical
  have h := tsum_ite_cutAtHeight_mul_prod_pow hQ 1 0 c
  simpa only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, one_mul,
    Function.iterate_zero_apply, hcons] using h

open scoped Classical in
/-- **A node at depth `n` together with a cut derivation.** At proper rows whose derivations from
every rule carry total mass one and `k ≤ n`: the derivations from `R` with a node at depth `n`
whose cut at height `k` is `c` carry the mass `c.prob Q · (1 − Π_S 𝔉_Q^{n-k}(0)_S ^ j_S)`, `j` the
number of labels of `c` at the cut by rule. -/
theorem tsum_lt_height_cutAtHeight {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k n : ℕ} (hkn : k ≤ n) {R : V}
    (c : G.CutDerivation k R) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight k = c then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
      ENNReal.ofReal (c.prob Q) * (1 - ∏ S,
        ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n - k] 0 S) ^ c.bottomCensus S) := by
  set P := ∏ S, ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n - k] 0 S) ^
    c.bottomCensus S
  have h0 := tsum_ite_cutAtHeight_mul_prod_pow hQ 0 (n - k) c
  have hz : (0 : V → ℝ≥0∞) * DerivationLaw.mass (G.rowsLaw Q hQ) =
      fun S => ENNReal.ofReal ((0 : V → ℝ) S) := by
    funext S
    simp
  rw [hz, iterate_treeStep_rowsLaw_eq_ofReal hQ (y := 0) (fun _ => le_rfl),
    Nat.add_sub_cancel' hkn] at h0
  simp only [Pi.zero_apply, DerivationLaw.prod_zero_pow_derivCensus] at h0
  have hsplit : ENNReal.ofReal (c.prob Q) =
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight k = c then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) + ENNReal.ofReal (c.prob Q) * P := by
    rw [← h0, ← tsum_ite_cutAtHeight_eq_prob hQ hcons c, ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    by_cases hj : τ.cutAtHeight k = c
    · by_cases hn : n < DerivationLaw.height τ
      · simp [hj, hn, not_le.2 hn]
      · simp [hj, hn, not_lt.1 hn]
    · simp [hj]
  have hBP : ENNReal.ofReal (c.prob Q) * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, mul_one]
  exact (ENNReal.sub_eq_of_eq_add hBP hsplit).symm

/-- **The size-biased tree cut at height `k` is a law.** At proper rows whose derivations from every
rule carry total mass one and `v > 0` with `M_Q v = v`, `M_Q` the mean matrix: over the cut
derivations from `R` at height `k`, the weights `⟨j, v⟩ · c.prob Q / v_R`, `j` the number of labels
of `c` at the cut by rule, sum to one. -/
theorem hasSum_dotProduct_bottomCensus_mul_prob {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {v : V → ℝ} (hv : ∀ R, 0 < v R)
    (hvm : G.meanMatrix Q *ᵥ v = v) (k : ℕ) (R : V) :
    HasSum (fun c : G.CutDerivation k R =>
      ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q / v R) 1 := by
  classical
  have hx0 : ∀ c : G.CutDerivation k R, 0 ≤ (fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v := fun c =>
    dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _) fun S => (hv S).le
  have hsum : ∑' c : G.CutDerivation k R,
      ENNReal.ofReal (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q) =
        ENNReal.ofReal (v R) := by
    rw [← tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct_of_mulVec_eq hQ (hcons R) k
      (fun S => (hv S).le) hvm]
    simp only [ENNReal.ofReal_mul (hx0 _), ← tsum_ite_cutAtHeight_eq_prob hQ hcons,
      ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [tsum_eq_single (τ.cutAtHeight k) fun c hc => if_neg (Ne.symm hc), if_pos rfl,
      bottomCensus_cutAtHeight, mul_comm]
  have h := ENNReal.hasSum_toReal (hsum ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun c => ENNReal.ofReal_ne_top), hsum,
    ENNReal.toReal_ofReal (hv R).le] at h
  have h' := h.div_const (v R)
  rw [div_self (hv R).ne'] at h'
  exact h'.congr_fun fun c => by
    rw [ENNReal.toReal_ofReal (mul_nonneg (hx0 c) (CutDerivation.prob_nonneg hQ.1 c))]

/-- **The size-biased tree with its distinguished line, cut at height `k`, is a law.** At proper
rows whose derivations from every rule carry total mass one and `v > 0` with `M_Q v = v`, `M_Q` the
mean matrix: over the cut derivations from `R` at height `k`, the probabilities of a cut derivation
with each of its lines sum to one. -/
theorem hasSum_sum_lineProb {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {v : V → ℝ} (hv : ∀ R, 0 < v R)
    (hvm : G.meanMatrix Q *ᵥ v = v) (k : ℕ) (R : V) :
    HasSum (fun c : G.CutDerivation k R =>
      ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb Q v c ℓ) 1 := by
  simpa only [CutDerivation.sum_lineProb Q hv] using
    hasSum_dotProduct_bottomCensus_mul_prob hQ hcons hv hvm k R

open scoped Classical in
/-- **Kesten's limit for the derivation cut at a finite depth.** At a proper law on a skeleton with
irreducible critical mean matrix `M_Q` (strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`,
`u ⬝ᵥ v = 1`) and a production of positive probability with at least two references: given a node at
depth `n`, the law of the derivation from `R` cut at height `k` converges, as `n → ∞`, at every cut
derivation and in total variation, to the law of the size-biased tree cut at height `k`, its line
forgotten, `c ↦ ⟨j, v⟩ · c.prob Q / v_R` with `j` the number of labels of `c` at the cut by rule. -/
theorem tendsto_cond_cutAtHeight_critical {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) (k : ℕ) :
    let L := G.rowsLaw Q hQ
    let condMass : ℕ → G.CutDerivation k R → ℝ := fun n c =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight k = c then
          DerivationLaw.derivMass L τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal
    let lim : G.CutDerivation k R → ℝ := fun c =>
      ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb Q v c ℓ
    (∀ c, lim c = ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q / v R) ∧
    (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
    Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0) := by
  intro L condMass lim
  have hcons := forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl
  have hlim : ∀ c, lim c = ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q / v R :=
    fun c => CutDerivation.sum_lineProb Q hv c
  have hpt : ∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c)) := fun c => by
    rw [hlim c]
    set j := c.bottomCensus with hj
    set B := ∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
      DerivationLaw.derivMass L τ else 0 with hB
    have hBtop : B ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun τ => ?_).trans
        (DerivationLaw.mass_le_one L R))
      split_ifs
      · exact le_rfl
      · exact zero_le
    have hle : ENNReal.ofReal (c.prob Q) ≤ B := by
      rw [← tsum_ite_cutAtHeight_eq_prob hQ hcons c]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      by_cases h : τ.cutAtHeight k = c
      · rw [if_pos h, if_pos (by rw [hj, ← h, bottomCensus_cutAtHeight])]
      · rw [if_neg h]
        exact zero_le
    have hp0 := CutDerivation.prob_nonneg hQ.1 c
    have hp : c.prob Q ≤ B.toReal := (ENNReal.ofReal_le_iff_le_toReal hBtop).1 hle
    have hcensus := (tendsto_cond_derivCensus_eq_critical hQ hM hnl hu hv hum hvm huv R k).1 j
    have h := hcensus.const_mul (c.prob Q / B.toReal)
    have hval : c.prob Q / B.toReal * (((fun S => (j S : ℝ)) ⬝ᵥ v) * B.toReal / v R) =
        ((fun S => (j S : ℝ)) ⬝ᵥ v) * c.prob Q / v R := by
      rcases eq_or_ne B.toReal 0 with h0 | h0
      · rw [le_antisymm (h0 ▸ hp) hp0]
        simp
      · field_simp
    rw [← hval]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [condMass]
    rw [tsum_lt_height_cutAtHeight hQ hcons hn c,
      tsum_lt_height_derivCensus_rowsLaw hQ hcons hn R j, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ← mul_div_assoc, ← mul_assoc]
    congr 2
    rcases eq_or_ne B.toReal 0 with h0 | h0
    · rw [le_antisymm (h0 ▸ hp) hp0]
      simp
    · exact div_mul_cancel₀ _ h0
  refine ⟨hlim, hpt, tendsto_tsum_abs_sub_of_hasSum_one (fun c => ?_)
    (hasSum_sum_lineProb hQ hcons hv hvm k R)
    (fun n c => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hpt⟩
  · rw [hlim c]
    exact div_nonneg (mul_nonneg (dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _)
      fun S => (hv S).le) (CutDerivation.prob_nonneg hQ.1 c)) (hv R).le
  · -- the conditional masses sum to one as soon as the condition has positive mass
    obtain ⟨c₀, hc₀⟩ : ∃ c, lim c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact zero_ne_one (hasSum_zero.unique
        ((hasSum_sum_lineProb hQ hcons hv hvm k R).congr_fun fun c => (hall c).symm))
    filter_upwards [(hpt c₀).eventually_ne hc₀] with n hn
    set D := ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass L τ else 0 with hD
    have hD0 : D.toReal ≠ 0 := fun h => hn (by simp only [condMass, ← hD, h, div_zero])
    have hDtop : D ≠ ⊤ := fun h => hD0 (by rw [h, ENNReal.toReal_top])
    set f : G.CutDerivation k R → ℝ≥0∞ := fun c => ∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ ∧ τ.cutAtHeight k = c then
        DerivationLaw.derivMass L τ else 0
    have hsum : ∑' c, f c = D := by
      simp only [f]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun τ => ?_
      rw [tsum_eq_single (τ.cutAtHeight k) fun c hc => if_neg fun h => hc h.2.symm]
      simp only [and_true]
    have hftop : ∑' c, f c ≠ ⊤ := hsum ▸ hDtop
    have h := ENNReal.hasSum_toReal hftop
    rw [← ENNReal.tsum_toReal_eq (fun c => ENNReal.ne_top_of_tsum_ne_top hftop c), hsum] at h
    have h' := h.div_const D.toReal
    rwa [div_self hD0] at h'

end PricedGrammars.Skeleton
