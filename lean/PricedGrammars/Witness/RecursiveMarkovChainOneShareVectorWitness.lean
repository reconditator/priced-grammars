/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfRows
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairStart

/-!
# Three chains that return with probability one and have one share vector on the vertices

The shares of a chain on its vertices, the part of the expected charge that goes through each step,
do not determine a chain with two outlets. The chain `a → c₁ | x₁ | x₂` with three calls that enter
at `a` has one share vector at three different rows, and at all three it returns with probability
one at finite expected charge.

## Main results

* `RecursiveMarkovChain.OneShareVectorWitness.exists_three_programs_vertexShare_eq` — the three
  chains, their common shares `2907`, `1`, `14` parts of `2922`, their return probabilities `1/8`,
  `3/8`, `4/7` by `x₂`, and the probabilities `1/28`, `3/20`, `1/3` of the step to `x₁` at the pair
  `(a, x₁)`.

## Modeling decisions

* The charge is one at every step except six at `a → x₂` and nine at the call `c₃`.

## Scope

One explicit set of steps and one charge. That the pair law and the outlet row at the start
determine a chain that returns with probability one, at the vertices reached from the start, is
`RecursiveMarkovChain.returnProb_eq_of_pairProb_eq`.

## Tags

recursive Markov chain, share vector, return probability, expected charge, returnable pair, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace OneShareVectorWitness

/-- The return vertices of the three calls of the chain `a → c₁ | x₁ | x₂`: `c₁` returns to `x₁` and
`c₂`, `c₂` to `x₁` and `c₃`, `c₃` to `c₁` and `c₃`, at the outlets `x₁` and `x₂`. -/
def back : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 4, 2], ![0, 0, 0, 0, 4, 3], ![0, 0, 0, 0, 1, 3],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

/-- The kinds of the chain `a → c₁ | x₁ | x₂`: `a = 0` is ordinary, `c₁, c₂, c₃ = 1, 2, 3` are
calls, `x₁, x₂ = 4, 5` outlets. -/
def kinds : Fin 6 → VertexKind := ![.ordinary, .call, .call, .call, .outlet, .outlet]

/-- The rows of the chain `a → c₁ | x₁ | x₂`, the three calls entering at `a`, at the
probabilities `p`, `q`, `u`. -/
def rows (p q u : ℝ≥0) (h : p + q + u = 1) : Rows (Fin 6) Unit where
  routine _ := ()
  kind := kinds
  row := ![![0, p, 0, 0, q, u], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
  inlet _ := 0
  returnVertex := back
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_six] using h
    all_goals simp [Fin.sum_univ_six]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The charges of the chain `a → c₁ | x₁ | x₂`: one everywhere, except six on the step `a → x₂` and
nine at the call `c₃`. -/
def charges : Fin 6 → Fin 6 → ℝ≥0 := fun v w =>
  if v = 0 ∧ w = 5 then 6 else if v = 3 then 9 else 1

theorem charges_pos (v w : Fin 6) : 0 < charges v w := by
  unfold charges
  split_ifs <;> norm_num

/-- The table of return probabilities at the probability `u` of returning by `x₂` in the chain
`a → c₁ | x₁ | x₂`. -/
def table (u : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![0, 0, 0, 0, 1 - u, u], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- **The chain from its data**: a nonnegative solution `a, c₁, c₂, c₃` of the four charge equations
read at the table certifies return with probability one, the table and the expected charges. Here
the rows are those of the chain `a → c₁ | x₁ | x₂` at the probabilities `p`, `q`, `u`, and the
charges are `charges`. -/
theorem returnProb_and_returningCharge_eq {p q u : ℝ≥0} {h : p + q + u = 1} {a c₁ c₂ c₃ : ℝ}
    (ha : 0 ≤ a) (h1 : 0 ≤ c₁)
    (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (ea : p * (1 + c₁) + q * 2 + u * 7 = a)
    (e1 : 1 + (a + ((1 - u) * 1 + u * c₂)) = c₁) (e2 : 1 + (a + ((1 - u) * 1 + u * c₃)) = c₂)
    (e3 : 9 + (a + ((1 - u) * c₁ + u * c₃)) = c₃) :
    (∀ v, ∑' x, (rows p q u h).program.returnProb v x = 1) ∧
      (∀ v x, (rows p q u h).ret v x = table u v x) ∧
      ∀ v, (rows p q u h).program.returningCharge
        ((rows p q u h).program.pairCharge (chargeOfSteps (rows p q u h).program charges)) v =
          ENNReal.ofReal ((![a, c₁, c₂, c₃, 1, 1] : Fin 6 → ℝ) v) := by
  have h' : (p : ℝ) + q + u = 1 := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := p.2
  have hq0 : (0 : ℝ) ≤ q := q.2
  have hu : (u : ℝ) ≤ 1 := by linarith
  have hu0 : (0 : ℝ) ≤ u := u.2
  refine (rows p q u h).returns_of_table charges_pos (t := table u) (fun v x => ?_) (fun v => ?_)
    (fun v hv x => ?_) (fun x hx => ?_) (fun c hc x => ?_) (fun v => ?_) (fun v hv => ?_)
    (fun x hx => ?_) (fun c hc => ?_)
  · fin_cases v <;> fin_cases x <;> simp [table, hu, hu0]
  · fin_cases v <;> simp [table, Fin.sum_univ_six]
  · change kinds v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [table, rows, Fin.sum_univ_six]
    · linarith
  · change kinds x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [table]
  · change kinds c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [table, rows, back, Fin.sum_univ_six]
  · fin_cases v <;> simp [ha, h1, h2, h3]
  · change kinds v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    simp [rows, charges, Fin.sum_univ_six]
    linarith
  · change kinds x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [charges]
  · change kinds c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    · simp [table, rows, back, charges, Fin.sum_univ_six]; linarith
    · simp [table, rows, back, charges, Fin.sum_univ_six]; linarith
    · simp [table, rows, back, charges, Fin.sum_univ_six]; linarith

/-- The shares at `a` of the chain `a → c₁ | x₁ | x₂` on the steps to `c₁`, `x₁`, `x₂`: `2907`, `1`
and `14` parts of `2922`. -/
def shares : Fin 6 → Fin 6 → ℝ≥0∞ := fun _ w =>
  ENNReal.ofReal ((![0, 2907 / 2922, 0, 0, 1 / 2922, 14 / 2922] : Fin 6 → ℝ) w)

theorem sameSteps {p q u p' q' u' : ℝ≥0} (h : p + q + u = 1) (h' : p' + q' + u' = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0) (hu' : u' ≠ 0) :
    SameSteps (rows p q u h).program (rows p' q' u' h').program := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v hv w => ?_⟩
  rw [Rows.program_transition, Rows.program_transition, ENNReal.coe_ne_zero, ENNReal.coe_ne_zero]
  change kinds v = _ at hv
  fin_cases v <;> first | exact absurd hv (by decide) | skip
  fin_cases w <;> simp [rows, hp, hq, hu, hp', hq', hu']

/-- **One chain with the shares**: at a nonnegative solution of the four charge equations with
`a > 0` and `u < 1`, whose steps from `a` carry `2907`, `1` and `14` parts of `2922` of the charge
`a`, the chain returns with probability one at finite expected charge, has the shares, returns by
`x₂` with probability `u`, and at the returnable pair `(a, x₁)` steps to `x₁` with probability
`q / (1 - u)`. Here the rows are those of the chain `a → c₁ | x₁ | x₂` at the probabilities `p`,
`q`, `u`, and the charges are `charges`. -/
theorem vertexShare_eq_shares {p q u : ℝ≥0} (h : p + q + u = 1) (hu1 : (u : ℝ) < 1) {a c₁ c₂ c₃ : ℝ}
    (ha : 0 < a)
    (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (s1 : p * (1 + c₁) / a = 2907 / 2922)
    (s2 : q * 2 / a = 1 / 2922) (s3 : u * 7 / a = 14 / 2922)
    (e1 : 1 + (a + ((1 - u) * 1 + u * c₂)) = c₁) (e2 : 1 + (a + ((1 - u) * 1 + u * c₃)) = c₂)
    (e3 : 9 + (a + ((1 - u) * c₁ + u * c₃)) = c₃) {k : ℝ} (hk : k = q / (1 - u)) :
    let 𝔡 := (rows p q u h).program
    (∀ v, ∑' x, 𝔡.returnProb v x = 1) ∧
      (∀ v, 𝔡.returningCharge (𝔡.pairCharge (chargeOfSteps 𝔡 charges)) v ≠ ⊤) ∧
      (∀ v, 𝔡.kind v = .ordinary → ∀ w, 𝔡.vertexShare charges v w = shares v w) ∧
      𝔡.returnProb 0 5 = u ∧ 𝔡.pairProb 0 4 (some 4) = ENNReal.ofReal k := by
  intro 𝔡
  have ea : p * (1 + c₁) + q * 2 + u * 7 = a := by
    rw [div_eq_iff ha.ne'] at s1 s2 s3
    rw [s1, s2, s3]
    ring
  obtain ⟨d1, d2, d3⟩ := returnProb_and_returningCharge_eq (h := h) ha.le h1 h2 h3 ea e1 e2 e3
  refine ⟨d1, fun v => ?_, fun v hv w => ?_, ?_, ?_⟩
  · rw [d3 v]
    exact ENNReal.ofReal_ne_top
  · change kinds v = _ at hv
    have hv0 : v = 0 := by fin_cases v <;> first | rfl | exact absurd hv (by decide)
    subst hv0
    unfold vertexShare shares
    rw [d3, d3, Rows.program_transition, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by
        fin_cases w <;> simp [ha.le, h1, h2, h3]), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      show (![a, c₁, c₂, c₃, 1, 1] : Fin 6 → ℝ) 0 = a from rfl, ← ENNReal.ofReal_div_of_pos ha]
    congr 1
    fin_cases w
    · simp [rows]
    · simpa [rows, charges] using s1
    · simp [rows]
    · simp [rows]
    · rw [← s2]
      simp [rows, charges]
      norm_num
    · rw [← s3]
      simp [rows, charges]
      norm_num
  · rw [← Rows.ofReal_ret, d2]
    simp [table]
  · have h4 := pairProb_ordinary_mul (𝔠 := 𝔡) (v := 0) rfl 4 4
    have h5 : 𝔡.returnProb 0 4 = ENNReal.ofReal (1 - u) := by
      rw [← Rows.ofReal_ret, d2]
      simp [table]
    have h6 : 𝔡.returnProb 4 4 = 1 := by
      rw [← Rows.ofReal_ret, d2]
      simp [table]
    have h7 : 𝔡.transition 0 4 = q := by
      rw [Rows.program_transition]
      simp [rows]
    rw [h5, h6, h7, mul_one] at h4
    have h8 : (0 : ℝ) < 1 - u := by linarith
    rw [hk, ENNReal.ofReal_div_of_pos h8, ENNReal.ofReal_coe_nnreal, ← h4,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 h8).ne' ENNReal.ofReal_ne_top]

/-- **Three chains that return with probability one have one share vector on the vertices.** On one
set of steps, with six vertices, two outlets and three calls, and at one positive charge, three
chains return with probability one from every vertex at finite expected charge and have the same
shares at every ordinary vertex, the charge of a step to a call including that of the called run.
They return by `x₂` with probabilities `1/8`, `3/8`, `4/7`, and at the returnable pair `(a, x₁)`
step to `x₁` with probabilities `1/28`, `3/20`, `1/3`. Here the charges are `charges` and the shares
are `shares`. -/
theorem exists_three_programs_vertexShare_eq :
    ∃ 𝔡 : Fin 3 → RecursiveMarkovChain (Fin 6) Unit,
      (∀ i j, SameSteps (𝔡 i) (𝔡 j)) ∧ (∀ i v, ∑' x, (𝔡 i).returnProb v x = 1) ∧
      (∀ i v, (𝔡 i).returningCharge ((𝔡 i).pairCharge (chargeOfSteps (𝔡 i) charges)) v ≠ ⊤) ∧
      (∀ i v, (𝔡 i).kind v = .ordinary → ∀ w, (𝔡 i).vertexShare charges v w = shares v w) ∧
      (fun i => (𝔡 i).returnProb 0 5) = ![ENNReal.ofReal (1 / 8), ENNReal.ofReal (3 / 8),
        ENNReal.ofReal (4 / 7)] ∧
      (fun i => (𝔡 i).pairProb 0 4 (some 4)) = ![ENNReal.ofReal (1 / 28), ENNReal.ofReal (3 / 20),
        ENNReal.ofReal (1 / 3)] := by
  have s1 : (27 / 32 : ℝ≥0) + 1 / 32 + 1 / 8 = 1 := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have s2 : (17 / 32 : ℝ≥0) + 3 / 32 + 3 / 8 = 1 := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have s3 : (2 / 7 : ℝ≥0) + 1 / 7 + 4 / 7 = 1 := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have P1 := vertexShare_eq_shares s1 (by push_cast; norm_num) (a := 1461 / 8) (c₁ := 643 / 3) (c₂
      := 716 / 3)
    (c₃ := 1300 / 3) (k := 1 / 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num)
  have P2 := vertexShare_eq_shares s2 (by push_cast; norm_num) (a := 4383 / 8) (c₁ := 1025) (c₂ :=
      1268)
    (c₃ := 1916) (k := 3 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num)
  have P3 := vertexShare_eq_shares s3 (by push_cast; norm_num) (a := 5844 / 7) (c₁ := 2906) (c₂ :=
      3622)
    (c₃ := 4875) (k := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num)
  have S12 := sameSteps s1 s2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have S13 := sameSteps s1 s3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have S23 := sameSteps s2 s3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have S11 := sameSteps s1 s1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have S22 := sameSteps s2 s2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have S33 := sameSteps s3 s3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have e1 : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have e2 : ((3 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (3 / 8) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have e3 : ((4 / 7 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4 / 7) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  revert P1 P2 P3 S12 S13 S23 S11 S22 S33
  generalize (rows _ _ _ s1).program = A
  generalize (rows _ _ _ s2).program = B
  generalize (rows _ _ _ s3).program = C
  rintro P1 P2 P3 S12 S13 S23 S11 S22 S33
  refine ⟨![A, B, C], fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [S11, S12, S13, S12.symm, S22, S23, S13.symm, S23.symm, S33]
  · fin_cases i
    exacts [P1.1, P2.1, P3.1]
  · fin_cases i
    exacts [P1.2.1, P2.2.1, P3.2.1]
  · fin_cases i
    exacts [P1.2.2.1, P2.2.2.1, P3.2.2.1]
  · funext i
    fin_cases i
    exacts [P1.2.2.2.1.trans e1, P2.2.2.2.1.trans e2, P3.2.2.2.1.trans e3]
  · funext i
    fin_cases i
    exacts [P1.2.2.2.2, P2.2.2.2.2, P3.2.2.2.2]

end OneShareVectorWitness

end RecursiveMarkovChain

end PricedGrammars
