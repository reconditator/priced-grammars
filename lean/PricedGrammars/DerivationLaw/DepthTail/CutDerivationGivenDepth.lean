/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeCutAtDepth
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.NonnegMatrix.OwnRate
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth

/-!
# The derivation cut at depth `m`, given a node at depth `n`, at every critical height

Cut a derivation at depth `m`: the nodes above depth `m` keep their productions and the nodes at
depth `m` are bare rule labels. Let `Q` be a proper law whose derivations all finish, `κ` the tail
vector at critical height `k + 1` (`IsTailVector`) and `R` a rule with `κ_R > 0`, that is, of
critical height `k + 1`. Given that a derivation from `R` has a node at depth `n`, the law of the
derivation cut at depth `m` converges as `n → ∞`, at every cut derivation and in total variation.
The limit gives a cut derivation `c` its probability under `Q` times `⟨j, κ⟩ / κ_R`, with `j` the
number of labels of `c` at the cut by rule. It is the law of a tree with a distinguished line: a
node `R` on the line draws its production `p` and the child the line goes to, a reference to `S`,
with probability `Q(p|R) κ_S / κ_R`, and the nodes off the line draw their productions from `Q`.
The line visits only rules where `κ` is positive.

## Main results

* `PricedGrammars.Skeleton.CutDerivation.lineProb_eq_of_harmonicOn` — for `v ≥ 0` fixed by `M_Q` at
  the rules of a set closed under references, at a root of the set with `v_R > 0`: the probability
  of a cut derivation with its line is `v` at the end of the line times `c.prob Q / v_R`. The
  vector `v` may vanish at rules of the set.
* `hasSum_dotProduct_bottomCensus_mul_prob_tailVector`,
  `hasSum_sum_lineProb_tailVector` — the limit is a law: its masses sum to one.
* `tendsto_cond_cutAtHeight_tailVector` — the limit of the cut derivation given a node at depth `n`,
  at every cut derivation and in total variation.
* `pos_lineEnd_of_lineProb_ne_zero` — the distinguished line ends at a rule where `κ` is
  positive.

## Modeling decisions

* **The hypotheses.** `Q` is a proper law (`Skeleton.IsProperLaw`) and the derivations from every
  rule carry total mass one (`hcons`). Nothing is assumed on the irreducibility of the mean matrix
  or on the periods of its classes. The tail vector is a hypothesis; it exists at every critical
  height (`exists_isTailVector_of_finish`).
* **The line.** The masses of a cut derivation with its line are `Skeleton.CutDerivation.lineProb`
  at the vector `κ`. A step of the line from a rule with `κ > 0` to a rule with `κ = 0` has the
  factor `0`, so a line has positive mass only if `κ` is positive all along it; the value
  `v_S / v_R = 0` at `v_R = 0` is never reached by a line of positive mass.
* **The law is read, not formed.** Every probability is a mass of the caller's rows law
  `Skeleton.rowsLaw Q hQ`, read in `ℝ` through `ENNReal.toReal`; conditional probabilities are
  ratios of masses.

## Scope

* Finite skeletons and proper laws whose derivations all finish, at rules of critical height at
  least one. The limit is given cut at every finite depth; no measure on infinite trees is formed.
* No rate of convergence is stated.

## Tags

critical branching, size-biased tree, distinguished line, reducible mean matrix, critical height
-/

@[expose] public section

open Filter PricedGrammars.DepthTail
open scoped Topology ENNReal Matrix

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Below a rule where `v` vanishes, `v` vanishes at the ends of the lines** of every cut
derivation of positive probability, for `v ≥ 0` fixed by `M_Q` on a set of rules closed under
references. Here `Q` is a proper law and the root lies in the set. -/
theorem CutDerivation.lineEnd_mul_prob_eq_zero {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) {L : Set V} (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ R ∈ L, (G.meanMatrix Q *ᵥ v) R = v R) {m : ℕ} {R : V} (c : G.CutDerivation m R)
    (ℓ : Line c) (hR : R ∈ L) (h0 : v R = 0) : v (lineEnd c ℓ) * c.prob Q = 0 := by
  classical
  induction c with
  | @pending R => exact mul_eq_zero_of_left h0 _
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change v (lineEnd (ch c.1 c.2) ℓ) *
      (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) = 0
    rcases (hQ.1 R p).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, mul_zero]
    · have hM := meanMatrix_pos_of_pos_of_mult_ne_zero (hQ.1 _) hp (Fin.pos c.2).ne'
      have h := ih c.1 c.2 ℓ (hL R hR _ hM.ne')
        (Matrix.apply_eq_zero_of_mulVec_apply_eq (G.offspringSystem Q hQ.1).meanMatrix_nonneg hv
          (hvL R hR) h0 hM)
      rw [← Finset.mul_prod_erase Finset.univ
        (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
      linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **The probability of a cut derivation with its line telescopes, where `v` may vanish.** Let
`v ≥ 0` be fixed by `M_Q` at the rules of a set `L` closed under references. At a root `R` of `L`
with `v_R > 0`, the probability of a cut derivation with its distinguished line is the value of `v`
at the rule where the line ends, times the probability of the cut derivation under `Q`, over `v_R`.
Here `Q` is a proper law. -/
theorem CutDerivation.lineProb_eq_of_harmonicOn {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) {L : Set V} (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ R ∈ L, (G.meanMatrix Q *ᵥ v) R = v R) {m : ℕ} {R : V} (c : G.CutDerivation m R)
    (ℓ : Line c) (hR : R ∈ L) (h0 : 0 < v R) :
    lineProb Q v c ℓ = v (lineEnd c ℓ) * c.prob Q / v R := by
  induction c with
  | @pending R =>
    change (1 : ℝ) = v R * 1 / v R
    rw [mul_one, div_self h0.ne']
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change Q R p * (v c.1 / v R) * lineProb Q v (ch c.1 c.2) ℓ *
      ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2) =
        v (lineEnd (ch c.1 c.2) ℓ) *
          (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) / v R
    rw [← Finset.mul_prod_erase Finset.univ
      (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
    rcases (hQ.1 R p).eq_or_lt with hp | hp
    · rw [← hp]
      simp
    · have hcL := hL R hR _ (meanMatrix_pos_of_pos_of_mult_ne_zero (hQ.1 _) hp
        (Fin.pos c.2).ne').ne'
      rcases (hv c.1).eq_or_lt with hc | hc
      · have h := lineEnd_mul_prob_eq_zero hQ hv hL hvL (ch c.1 c.2) ℓ hcL hc.symm
        rw [← hc, zero_div, mul_zero, zero_mul, zero_mul]
        symm
        rw [div_eq_zero_iff]
        left
        linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h
      · rw [ih c.1 c.2 ℓ hcL hc]
        have h1 := h0.ne'
        have h2 := hc.ne'
        field_simp

/-- **The line forgotten, where `v` may vanish**: for a proper law `Q`, a vector `v ≥ 0` fixed by
`M_Q` at the rules of a set closed under references, and a root `R` of the set with `v_R > 0`, the
probabilities of a cut derivation with each of its lines sum to `⟨j, v⟩ · c.prob Q / v_R`, `j` the
number of its labels at the cut by rule. -/
theorem CutDerivation.sum_lineProb_of_harmonicOn {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) {L : Set V} (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ R ∈ L, (G.meanMatrix Q *ᵥ v) R = v R) {m : ℕ} {R : V} (c : G.CutDerivation m R)
    (hR : R ∈ L) (h0 : 0 < v R) :
    ∑ ℓ : Line c, lineProb Q v c ℓ =
      ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ v) * c.prob Q / v R := by
  rw [Finset.sum_congr rfl fun ℓ _ => lineProb_eq_of_harmonicOn hQ hv hL hvL c ℓ hR h0,
    ← Finset.sum_div, ← Finset.sum_mul, sum_lineEnd]

/-- The rules of critical height at most `k + 1` are closed under references. Here the height is
read for the mean matrix of a proper law `Q`. -/
theorem ruleHeight_le_of_meanMatrix_ne_zero {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (k : ℕ) :
    ∀ R ∈ {R | ruleHeight (G.meanMatrix Q) R ≤ k + 1}, ∀ S, G.meanMatrix Q R S ≠ 0 →
      S ∈ {R | ruleHeight (G.meanMatrix Q) R ≤ k + 1} := fun _ hR _ hS =>
  Nat.le_of_lt_succ
    (ruleHeight_lt_of_apply_ne_zero (G.offspringSystem Q hQ.1).meanMatrix_nonneg (k := k + 2)
    (Nat.lt_succ_of_le hR) hS)

/-- **The masses of the cut derivation at the tail vector, summed over its lines.** At a rule `R`
with `κ_R > 0`, `κ` the tail vector at critical height `k + 1`: over the lines of a cut derivation
`c`, the products of the steps `Q(p|R) κ_S / κ_R` along the line and of the probabilities under `Q`
off the line sum to `⟨j, κ⟩ · c.prob Q / κ_R`, `j` the number of labels of `c` at the cut by rule.
Here `Q` is a proper law. -/
theorem sum_lineProb_tailVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V} (hR : 0 < κ R) {m : ℕ}
    (c : G.CutDerivation m R) :
    ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb Q κ c ℓ =
      ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) * c.prob Q / κ R :=
  CutDerivation.sum_lineProb_of_harmonicOn hQ hκ.nonneg
    (ruleHeight_le_of_meanMatrix_ne_zero hQ k)
    (fun _ hT => hκ.mulVec_apply (isProbabilistic_offspringSystem hQ) hT) c
    ((hκ.pos_iff R).1 hR).2 hR

/-- **The distinguished line stays where the tail vector is positive**: a line of nonzero
probability at the tail vector `κ` at critical height `k + 1`, from a rule with `κ_R > 0`, ends at a
rule where `κ` is positive, that is, at a rule of critical height `k + 1`. Here `Q` is a proper law.
-/
theorem pos_lineEnd_of_lineProb_ne_zero {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V} (hR : 0 < κ R) {m : ℕ}
    (c : G.CutDerivation m R) (ℓ : CutDerivation.Line c)
    (h : CutDerivation.lineProb Q κ c ℓ ≠ 0) :
    0 < κ (CutDerivation.lineEnd c ℓ) ∧
      ruleHeight (G.meanMatrix Q) (CutDerivation.lineEnd c ℓ) = k + 1 := by
  rw [CutDerivation.lineProb_eq_of_harmonicOn hQ hκ.nonneg
    (ruleHeight_le_of_meanMatrix_ne_zero hQ k)
    (fun _ hT => hκ.mulVec_apply (isProbabilistic_offspringSystem hQ) hT) c ℓ
    ((hκ.pos_iff R).1 hR).2 hR] at h
  have h1 : 0 < κ (CutDerivation.lineEnd c ℓ) := (hκ.nonneg _).lt_of_ne fun h0 => h (by
    rw [← h0, zero_mul, zero_div])
  exact ⟨h1, (hκ.pos_iff_ruleHeight_eq _).1 h1⟩

/-- **The limit of the cut derivation is a law**: at a rule `R` with `κ_R > 0`, `κ` the tail vector
at critical height `k + 1` of a proper law whose derivations all finish, the numbers
`⟨j, κ⟩ · c.prob Q / κ_R` over the cut derivations at depth `m`, `j` the number of labels of `c` at
the cut by rule, sum to one. -/
theorem hasSum_dotProduct_bottomCensus_mul_prob_tailVector {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V} (hR : 0 < κ R)
    (m : ℕ) : HasSum (fun c : G.CutDerivation m R =>
      ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) * c.prob Q / κ R) 1 := by
  classical
  have hx0 : ∀ c : G.CutDerivation m R, 0 ≤ (fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ := fun c =>
    dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _) hκ.nonneg
  have hpow : ((G.meanMatrix Q ^ m) *ᵥ κ) R = κ R :=
    hκ.pow_mulVec_apply (isProbabilistic_offspringSystem hQ) m ((hκ.pos_iff R).1 hR).2
  have hsum : ∑' c : G.CutDerivation m R,
      ENNReal.ofReal (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) * c.prob Q) =
        ENNReal.ofReal (κ R) := by
    rw [← hpow, ← tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct hQ (hcons R) m hκ.nonneg]
    simp only [ENNReal.ofReal_mul (hx0 _), ← tsum_ite_cutAtHeight_eq_prob hQ hcons,
      ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [tsum_eq_single (τ.cutAtHeight m) fun c hc => if_neg (Ne.symm hc), if_pos rfl,
      bottomCensus_cutAtHeight, mul_comm]
  have h := ENNReal.hasSum_toReal (hsum ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun c => ENNReal.ofReal_ne_top), hsum,
    ENNReal.toReal_ofReal hR.le] at h
  have h' := h.div_const (κ R)
  rw [div_self hR.ne'] at h'
  exact h'.congr_fun fun c => by
    rw [ENNReal.toReal_ofReal (mul_nonneg (hx0 c) (CutDerivation.prob_nonneg hQ.1 c))]

/-- **The tree with its distinguished line, cut at depth `m`, is a law at every critical height**:
over the cut derivations from `R` and their lines, the products of the steps `Q(p|R) κ_S / κ_R`
along the line and of the probabilities under `Q` off the line sum to one. Here `Q` is a proper law
whose derivations all finish, `κ` is the tail vector at critical height `k + 1` and `κ_R > 0`. -/
theorem hasSum_sum_lineProb_tailVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V} (hR : 0 < κ R) (m : ℕ) :
    HasSum (fun c : G.CutDerivation m R =>
      ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb Q κ c ℓ) 1 := by
  simpa only [sum_lineProb_tailVector hQ hκ hR] using
    hasSum_dotProduct_bottomCensus_mul_prob_tailVector hQ hcons hκ hR m

open scoped Classical in
/-- **The derivation near its root, given a node at depth `n`, at every critical height.** `Q`
is a proper law whose derivations all finish, `κ` the tail vector at critical height `k + 1` and
`R` a rule with `κ_R > 0`; nothing is assumed on the irreducibility of the mean matrix or on
periods. Given a node at depth `n`, the law of the derivation from `R` cut at depth `m`
converges, as `n → ∞`, at every cut derivation and in total variation (the series being summable
at every `n`), to the law of the tree with a distinguished line whose steps from `R` to `S`
through the production `p` have probability `Q(p|R) κ_S / κ_R`, its line forgotten: to `c ↦ ⟨j,
κ⟩ · c.prob Q / κ_R` with `j` the number of labels of `c` at the cut by rule. -/
theorem tendsto_cond_cutAtHeight_tailVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) (R : V) (hR : 0 < κ R) (m : ℕ) :
    let L := G.rowsLaw Q hQ
    let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
          DerivationLaw.derivMass L τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal
    let lim : G.CutDerivation m R → ℝ := fun c =>
      ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb Q κ c ℓ
    (∀ c, lim c = ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) * c.prob Q / κ R) ∧
    HasSum lim 1 ∧
    (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
    (∀ n, Summable fun c => |condMass n c - lim c|) ∧
    Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0) := by
  intro L condMass lim
  have hlim : ∀ c, lim c = ((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) * c.prob Q / κ R :=
    fun c => sum_lineProb_tailVector hQ hκ hR c
  have hone : HasSum lim 1 := hasSum_sum_lineProb_tailVector hQ hcons hκ hR m
  have hpt : ∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c)) := fun c => by
    rw [hlim c]
    set j := c.bottomCensus with hj
    set B := ∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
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
      by_cases h : τ.cutAtHeight m = c
      · rw [if_pos h, if_pos (by rw [hj, ← h, bottomCensus_cutAtHeight])]
      · rw [if_neg h]
        exact zero_le
    have hp0 := CutDerivation.prob_nonneg hQ.1 c
    have hp : c.prob Q ≤ B.toReal := (ENNReal.ofReal_le_iff_le_toReal hBtop).1 hle
    have hcensus := (tendsto_cond_derivCensus_tailVector Q hQ hcons hκ R hR m).1 j
    have h := hcensus.const_mul (c.prob Q / B.toReal)
    have hval : c.prob Q / B.toReal * (((fun S => (j S : ℝ)) ⬝ᵥ κ) * B.toReal / κ R) =
        ((fun S => (j S : ℝ)) ⬝ᵥ κ) * c.prob Q / κ R := by
      rcases eq_or_ne B.toReal 0 with h0 | h0
      · rw [le_antisymm (h0 ▸ hp) hp0]
        simp
      · field_simp
    rw [← hval]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [condMass]
    rw [tsum_lt_height_cutAtHeight hQ hcons hn c,
      tsum_lt_height_derivCensus_rowsLaw hQ hcons hn R j, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ← mul_div_assoc, ← mul_assoc]
    congr 2
    rcases eq_or_ne B.toReal 0 with h0 | h0
    · rw [le_antisymm (h0 ▸ hp) hp0]
      simp
    · exact div_mul_cancel₀ _ h0
  -- the masses with a node at depth `n`, over the cut derivations, add up to the condition's mass
  have hsum : ∀ n, HasSum (fun c => condMass n c)
      ((∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal) := fun n => by
    set D := ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass L τ else 0 with hD
    have hDtop : D ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun τ => ?_).trans
        (DerivationLaw.mass_le_one L R))
      split_ifs
      · exact le_rfl
      · exact zero_le
    set f : G.CutDerivation m R → ℝ≥0∞ := fun c => ∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
        DerivationLaw.derivMass L τ else 0
    have hsum : ∑' c, f c = D := by
      simp only [f]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun τ => ?_
      rw [tsum_eq_single (τ.cutAtHeight m) fun c hc => if_neg fun h => hc h.2.symm]
      simp only [and_true]
    have hftop : ∑' c, f c ≠ ⊤ := hsum ▸ hDtop
    have h := ENNReal.hasSum_toReal hftop
    rw [← ENNReal.tsum_toReal_eq (fun c => ENNReal.ne_top_of_tsum_ne_top hftop c), hsum] at h
    exact h.div_const D.toReal
  refine ⟨hlim, hone, hpt, fun n => summable_abs_iff.2 ((hsum n).summable.sub hone.summable),
    tendsto_tsum_abs_sub_of_hasSum_one (fun c => ?_) hone
      (fun n c => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hpt⟩
  · rw [hlim c]
    exact div_nonneg (mul_nonneg (dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _)
      hκ.nonneg) (CutDerivation.prob_nonneg hQ.1 c)) hR.le
  · obtain ⟨c₀, hc₀⟩ : ∃ c, lim c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact zero_ne_one (hasSum_zero.unique (hone.congr_fun fun c => (hall c).symm))
    filter_upwards [(hpt c₀).eventually_ne hc₀] with n hn
    have h := hsum n
    rwa [div_self fun h0 => hn (by simp only [condMass, h0, div_zero])] at h

end

end PricedGrammars.Skeleton
