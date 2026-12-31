/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfVertexLaw
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# A recursive program that needs a charge floor (the pass/stop chain at `c = 4` as a one-outlet
program)

One routine with the ordinary vertices `R_n` (`n ≥ 0`) and one outlet `x`; `R_n` steps to `R_{n+1}`
(charge `4^{-n}`) or to `x` (charge `1/2`), `x` has one terminal production (charge `1/2`); shares
`1/2, 1/2` at `R_n`, `1` at `x`. The pricing of this program is that of the pass/stop chain (the
outlet's solved
charge is `1/2`, so the step to the outlet has production charge `1`), the charge has a
per-rule floor and no charge floor, and the run from `R_0` under the output law at the least
solved charge reaches the
outlet with probability at most `22/27`.

## Main results

* `FloorlessProgram.chargedLfp_eq` — the least fixed point is `1/2` at the outlet and the least
  fixed
  point of the pass/stop chain at `R_n`.
* `FloorlessProgram.qq_le` — `Γ̄(R_n) ≤ 4·4^{-n}`.
* `FloorlessProgram.extinction_le` — the finishing probability of the priced law at `R_0` is at
  most `22/27`.
* `FloorlessProgram.nonReturn_ge` — the chain read from the priced law fails to return from `R_0`
  with probability at least `5/27`.
* `FloorlessProgram.program_needs_floor` — the whole statement.

## Modeling decisions

* The program is a `RecursiveMarkovChain` on `Option ℕ`: `none` is the outlet, `some n` is `R_n`;
  its rows (`1/2, 1/2`) only fix the vertex skeleton, the pricing never reads them.
* "The run returns" is read as the outcome probability of `ofVertexLaw` at the outlet; with one
  outlet it is the finishing probability of the derivation
  (`extinctionVector_vertexLaw_eq_outcomeProb`).
* The law is priced at the least fixed point, a solved charge by `isSolvedCharge_chargedLfp`
  (positive rule floor), not by a charge floor.

## Scope

The bounds and the non-return statement are at `c = 4` (`FloorlessProgram.qq_le`,
`FloorlessProgram.extinction_le`, `FloorlessProgram.nonReturn_ge`); the transcription lemmas hold at
every base `c` (`FloorlessProgram.chargedLfp_eq`, `FloorlessProgram.phi_some_eq_pass`). The lower
bound on `Γ̄(R_n)`, the return behaviour at other bases and a finishing-ratio bound are not treated
here.

## Tags

witness, recursive Markov chain, charge floor, pass/stop chain, outlet, non-return
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace FloorlessProgram

/-- The one-routine, one-outlet program: vertices `none` (the outlet `x`) and `some n` (`R_n`). -/
def prog : RecursiveMarkovChain (Option ℕ) Unit where
  routine _ := ()
  kind v := match v with
    | none => .outlet
    | some _ => .ordinary
  transition v := match v with
    | none => PMF.pure none
    | some n => (PMF.ofFintype (fun _ : Bool => (2⁻¹ : ℝ≥0∞))
      (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)).map
      fun b => if b then some (n + 1) else none
  inlet v := v
  returnVertex v _ := v
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem isVertexStep_some (n : ℕ) (v : Option ℕ) :
    prog.IsVertexStep (some n) v ↔ v = some (n + 1) ∨ v = none := by
  have hk : prog.kind (some n) = .ordinary := rfl
  have hm : prog.transition (some n) v ≠ 0 ↔ v = some (n + 1) ∨ v = none := by
    rw [← PMF.mem_support_iff]
    change v ∈ (PMF.map _ _).support ↔ _
    rw [PMF.mem_support_map_iff]
    constructor
    · rintro ⟨b, -, rfl⟩
      cases b <;> simp
    · rintro (rfl | rfl)
      · exact ⟨true, by simp, rfl⟩
      · exact ⟨false, by simp, rfl⟩
  unfold IsVertexStep
  rw [← hm]
  simp [hk]

theorem isVertexStep_none (v : Option ℕ) : prog.IsVertexStep none v ↔ v = none := by
  simp [IsVertexStep, prog]

/-- The skeleton of the program. -/
abbrev G : CountableSkeleton (Option ℕ) := prog.vertexSkeleton

/-- The pass production of `R_n`. -/
def passP (n : ℕ) : G.Production (some n) :=
  ⟨some (n + 1), (isVertexStep_some n _).2 (Or.inl rfl)⟩

/-- The step of `R_n` to the outlet. -/
def stopP (n : ℕ) : G.Production (some n) := ⟨none, (isVertexStep_some n _).2 (Or.inr rfl)⟩

/-- The terminal production of the outlet. -/
def outP : G.Production none := ⟨none, (isVertexStep_none _).2 rfl⟩

/-- The two productions of `R_n`. -/
def prodEquiv (n : ℕ) : Bool ≃ G.Production (some n) where
  toFun b := if b then passP n else stopP n
  invFun p := decide (p.1 = some (n + 1))
  left_inv b := by cases b <;> simp [passP, stopP]
  right_inv p := by
    obtain ⟨v, hv⟩ := p
    rcases (isVertexStep_some n v).1 hv with rfl | rfl <;>
      exact Subtype.ext (by simp [passP, stopP])

theorem tsum_prod_some (n : ℕ) (f : G.Production (some n) → ℝ≥0∞) :
    ∑' p, f p = f (passP n) + f (stopP n) := by
  rw [← (prodEquiv n).tsum_eq, tsum_bool, add_comm]
  simp [prodEquiv]

theorem tsum_prod_none (f : G.Production none → ℝ≥0∞) : ∑' p, f p = f outP := by
  rw [tsum_eq_single outP]
  intro p hp
  exact absurd (Subtype.ext (((isVertexStep_none _).1 p.2).trans rfl)) hp

/-- The charge: pass step `c^{-n}`, step to the outlet `1/2`, the outlet's production `1/2`. -/
def charge (c : ℝ≥0) : ∀ v, G.Production v → ℝ≥0 := fun v p =>
  match v, p with
  | none, _ => 2⁻¹
  | some n, p => if p.1 = none then 2⁻¹ else c⁻¹ ^ n

/-- The shares: `1/2, 1/2` at `R_n`, `1` at the outlet. -/
def shares : ∀ v, G.Production v → ℝ≥0∞ := fun v _ =>
  match v with
  | none => 1
  | some _ => 2⁻¹

theorem isShareProfile_shares : G.IsShareProfile shares := by
  refine ⟨fun v p => ?_, fun v => ?_⟩
  · cases v <;> simp [shares]
  · cases v with
    | none =>
      rw [shareScale, tsum_prod_none]
      simp [shares]
    | some n =>
      simp only [shareScale, shares, tsum_prod_some]
      exact ENNReal.inv_two_add_inv_two

theorem productive : G.Productive := by
  intro v
  have hout : G.IsProductive none :=
    .step outP fun S hS => by
      rw [vertexSkeleton_mult_outlet rfl] at hS
      exact absurd rfl hS
  cases v with
  | none => exact hout
  | some n =>
    refine .step (stopP n) fun S hS => ?_
    rw [vertexSkeleton_mult_ordinary rfl, Finsupp.single_apply] at hS
    split_ifs at hS with h
    · exact h ▸ hout
    · exact absurd rfl hS

theorem prodCharge_pass (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    G.prodCharge (charge c) x (passP n) = (c⁻¹ ^ n : ℝ≥0) + x (some (n + 1)) := by
  rw [prodCharge_eq_tsum, vertexSkeleton_mult_ordinary rfl]
  simp [charge, passP, Finsupp.single_apply]

theorem prodCharge_stop (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    G.prodCharge (charge c) x (stopP n) = 2⁻¹ + x none := by
  rw [prodCharge_eq_tsum, vertexSkeleton_mult_ordinary rfl]
  simp [charge, stopP, Finsupp.single_apply]

theorem prodCharge_out (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) :
    G.prodCharge (charge c) x outP = 2⁻¹ := by
  rw [prodCharge_eq_tsum, vertexSkeleton_mult_outlet rfl]
  simp [charge]

theorem phi_none (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) :
    G.chargedPhiAtShares (charge c) shares x none = 2⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_prod_none, prodCharge_out]
  simp [shares]

theorem phi_some (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    G.chargedPhiAtShares (charge c) shares x (some n) =
      (2⁻¹ / ((c⁻¹ ^ n : ℝ≥0) + x (some (n + 1))) + 2⁻¹ / (2⁻¹ + x none))⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_prod_some, prodCharge_pass, prodCharge_stop]
  rfl

open SolvedChargeContinuumWitness in
/-- The pass/stop chain's pricing step at `R_n` is the program's, at a state with outlet value
`1/2`. Here, at every base `c`, the program has the charge `charge c` and the shares `shares`, and
the pass/stop chain has the charge `passCharge c` and equal shares. -/
theorem phi_some_eq_pass (c : ℝ≥0) (x : Option ℕ → ℝ≥0∞) (hx : x none = 2⁻¹) (n : ℕ) :
    G.chargedPhiAtShares (charge c) shares x (some n) =
      (passChain 1).chargedPhiAtShares (passCharge c) halfShares (fun k => x (some k)) n := by
  refine (Eq.trans ?_ (chain_chargedPhiAtShares_apply (P := fun _ => Bool)
    (k := fun _ b => 1 * b.toNat) (passCharge c) halfShares _ n).symm)
  rw [phi_some, hx, chainPricingStep, tsum_bool]
  simp only [passCharge, halfShares, Bool.false_eq_true, if_false, if_true, Bool.toNat_false,
    Bool.toNat_true, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  rw [ENNReal.inv_two_add_inv_two, add_comm]
  simp

theorem shares_unnormalized : G.IsUnnormalizedShares shares := isShareProfile_shares.1

theorem hasPositiveRuleFloor {c : ℝ≥0} (hc : c ≠ 0) :
    G.HasPositiveRuleFloor (charge c) shares := by
  intro v
  cases v with
  | none =>
    rw [tsum_prod_none]
    simp [shares, charge]
  | some n =>
    rw [tsum_prod_some]
    have h1 : ((charge c (some n) (passP n) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      simp [charge, passP, hc]
    simp only [shares, charge, passP, stopP]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · exact ENNReal.div_ne_top (by simp) (by simpa [charge, passP] using h1)
    · exact ENNReal.div_ne_top (by simp) (by simp)

open SolvedChargeContinuumWitness in
/-- **The least fixed point of the program's pricing** is the outlet value `1/2` and, at `R_n`, the
least fixed point of the pass/stop chain `Γ̄(R_n)`. Here, at every base `c`, the program has the
charge `charge c` and the shares `shares`, and the pass/stop chain has the charge `passCharge c` and
equal shares. -/
theorem chargedLfp_eq (c : ℝ≥0) :
    G.chargedLfp (charge c) shares none = 2⁻¹ ∧
    ∀ n, G.chargedLfp (charge c) shares (some n) =
      (passChain 1).chargedLfp (passCharge c) halfShares n := by
  have hn : G.chargedLfp (charge c) shares none = 2⁻¹ := by
    conv_lhs => rw [← chargedPhiAtShares_chargedLfp (G := G) (charge c) shares]
    exact phi_none c _
  refine ⟨hn, fun n => le_antisymm ?_ ?_⟩
  · let Y : Option ℕ → ℝ≥0∞ := fun v =>
      v.elim 2⁻¹ ((passChain 1).chargedLfp (passCharge c) halfShares)
    have hY : G.chargedPhiAtShares (charge c) shares Y ≤ Y := by
      intro v
      cases v with
      | none => exact (phi_none c Y).le
      | some k =>
        rw [phi_some_eq_pass c Y rfl k]
        exact (congrFun (chargedPhiAtShares_chargedLfp (G := passChain 1) (passCharge c)
          halfShares) k).le
    exact (OrderHom.lfp_le _ hY) (some n)
  · have h : (passChain 1).chargedLfp (passCharge c) halfShares ≤
        fun k => G.chargedLfp (charge c) shares (some k) := by
      refine OrderHom.lfp_le _ fun k => ?_
      rw [← phi_some_eq_pass c _ hn k]
      exact (congrFun (chargedPhiAtShares_chargedLfp (G := G) (charge c) shares) (some k)).le
    exact h n

/-- The lower bounds `ℓ_n` for never stopping: `5/27, 5/9`, then `1 − (8/3)4^{-n}`. -/
def ell (n : ℕ) : ℝ := if n = 0 then 5 / 27 else if n = 1 then 5 / 9 else 1 - 8 / 3 * (1 / 4) ^ n

theorem ell_mem (n : ℕ) : 0 ≤ ell n ∧ ell n ≤ 1 := by
  unfold ell
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have h2 : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    constructor <;> nlinarith

/-- **The real step of the non-return bound**: from `0 ≤ q_n ≤ 4·4^{-n}` and the recurrence
`q_n = (1/2 + (1/2)/(4^{-n} + q_{n+1}))⁻¹`, `ℓ_n ≤ (1 − q_n/2)·ℓ_{n+1}`. -/
theorem ell_step (q : ℕ → ℝ) (h0 : ∀ n, 0 ≤ q n) (hb : ∀ n, q n ≤ 4 * (1 / 4) ^ n)
    (hr : ∀ n, q n = (1 / 2 + (1 / 2) / ((1 / 4) ^ n + q (n + 1)))⁻¹) (n : ℕ) :
    ell n ≤ (1 - q n / 2) * ell (n + 1) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h1 : q 1 ≤ 1 := by simpa using hb 1
      have hD : 0 < (1 / 4 : ℝ) ^ 0 + q 1 := by have := h0 1; norm_num; linarith
      have : q 0 ≤ 4 / 3 := by
        rw [hr 0]
        refine inv_le_of_inv_le₀ (by norm_num) ?_
        have : (1 / 4 : ℝ) ≤ 1 / 2 / ((1 / 4) ^ 0 + q 1) := by
          rw [le_div_iff₀ hD]; norm_num; linarith
        norm_num; linarith
      simp only [ell]; norm_num; nlinarith
    · have h1 : q 2 ≤ 1 / 4 := by have := hb 2; norm_num at this; linarith
      have hD : 0 < (1 / 4 : ℝ) ^ 1 + q 2 := by have := h0 2; norm_num; linarith
      have : q 1 ≤ 2 / 3 := by
        rw [hr 1]
        refine inv_le_of_inv_le₀ (by norm_num) ?_
        have : (1 : ℝ) ≤ 1 / 2 / ((1 / 4) ^ 1 + q 2) := by
          rw [le_div_iff₀ hD]; norm_num; linarith
        norm_num; linarith
      simp only [ell]; norm_num; nlinarith
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn1' : n + 1 ≠ 0 := by omega
    have hn1'' : n + 1 ≠ 1 := by omega
    simp only [ell, hn0, hn1, hn1', hn1'', if_false]
    have ht : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have ht0 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    have := hb n
    have := h0 n
    rw [pow_succ]
    nlinarith [mul_nonneg ht0.le ht0.le]

open SolvedChargeContinuumWitness

/-- the least fixed point of the pass/stop chain at `c = 4` and the equal shares `1/2`, read in `ℝ`.
-/
def qq (n : ℕ) : ℝ := ((passChain 1).chargedLfp (passCharge 4) halfShares n).toReal

theorem qq_nonneg (n : ℕ) : 0 ≤ qq n := ENNReal.toReal_nonneg

/-- **The least fixed point at `c = 4` is at most `4·4^{-n}`**: `Γ̄(R_n) ≤ 4·4^{-n}` on the
pass/stop chain with the stop charged `1` and the pass of `R_n` charged `4^{-n}`, at the equal
shares `1/2`. -/
theorem qq_le (n : ℕ) : qq n ≤ 4 * (1 / 4) ^ n := by
  have h := chargedLfp_le (c := 4) (bs := 1) (by norm_num) n
  have := ENNReal.toReal_le_of_le_ofReal
    (by simp only [NNReal.coe_ofNat, Nat.cast_one]; norm_num) h
  simp only [NNReal.coe_ofNat, Nat.cast_one] at this
  convert this using 1
  · rfl
  · norm_num

theorem qq_rec (n : ℕ) : qq n = (1 / 2 + (1 / 2) / ((1 / 4) ^ n + qq (n + 1)))⁻¹ := by
  have h := toReal_eq (c := 4) (bs := 1) (by norm_num) (isSolvedCharge_least (c := 4) (bs := 1)
    (by norm_num)) n
  simp only [NNReal.coe_ofNat, Nat.cast_one, one_mul] at h
  unfold qq
  rw [h]
  norm_num

/-- The program's least fixed point at `c = 4` is a solved charge. Here the program has the charge
`charge 4` and the shares `shares`. -/
theorem solved4 : G.IsSolvedCharge (charge 4) shares (G.chargedLfp (charge 4) shares) :=
  isSolvedCharge_chargedLfp productive shares_unnormalized (hasPositiveRuleFloor (by norm_num))

theorem X_some (n : ℕ) : G.chargedLfp (charge 4) shares (some n) = ENNReal.ofReal (qq n) := by
  rw [(chargedLfp_eq 4).2 n]
  exact (ENNReal.ofReal_toReal
    ((isSolvedCharge_least (c := 4) (bs := 1) (by norm_num)).ne_top n)).symm

/-- The law priced at the program's least fixed point at `c = 4`. -/
def Q4 : G.ProperLaw := solved4.pricedLaw

theorem rows_stop (n : ℕ) : Q4.rows (some n) (stopP n) = ENNReal.ofReal (qq n / 2) := by
  have hr : Q4.rows = G.pricingOutput (charge 4) shares (G.chargedLfp (charge 4) shares) :=
    solved4.pricedLaw_rows
  rw [hr, pricingOutput_apply, prodCharge_stop, (chargedLfp_eq 4).1, X_some,
    ENNReal.inv_two_add_inv_two, div_one]
  change 2⁻¹ * _ = _
  rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem rows_pass (n : ℕ) : Q4.rows (some n) (passP n) = ENNReal.ofReal (1 - qq n / 2) := by
  have h := Q4.tsum_rows (some n)
  rw [tsum_prod_some, rows_stop] at h
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ENNReal.ofReal_sub _ (by
    have := qq_nonneg n; positivity), ENNReal.ofReal_one]

theorem qq_le_two (n : ℕ) : qq n ≤ 2 := by
  have h := Q4.tsum_rows (some n)
  rw [tsum_prod_some, rows_stop] at h
  have : ENNReal.ofReal (qq n / 2) ≤ 1 := by rw [← h]; exact le_add_self
  have := (ENNReal.ofReal_le_one.1 this)
  linarith

/-- **The finishing probability of the priced law from `R_0` is at most `22/27`** at `c = 4`. -/
theorem extinction_le :
    G.extinctionVector Q4.rows (some 0) ≤ ENNReal.ofReal (22 / 27) := by
  let s : Option ℕ → ℝ≥0∞ := fun v => v.elim 1 fun n => ENNReal.ofReal (1 - ell n)
  have hs : G.generatingMap Q4.rows s ≤ s := by
    intro v
    cases v with
    | none =>
      have h := Q4.tsum_rows none
      rw [tsum_prod_none] at h
      rw [generatingMap_apply, tsum_prod_none, vertexSkeleton_mult_outlet rfl]
      simp only [ProperLaw.rows_apply, Finsupp.prod_zero_index, mul_one, s, Option.elim]
      exact h.le
    | some n =>
      rw [generatingMap_apply, tsum_prod_some, vertexSkeleton_mult_ordinary rfl,
        vertexSkeleton_mult_ordinary rfl, rows_pass, rows_stop]
      simp only [passP, stopP, Finsupp.prod_single_index, pow_zero, pow_one, s, Option.elim]
      have hq := qq_le_two n
      have h0 := qq_nonneg n
      have hl := ell_mem (n + 1)
      rw [← ENNReal.ofReal_mul (by linarith), mul_one, ← ENNReal.ofReal_add (by
        have := ell_mem (n + 1); nlinarith) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := ell_step qq qq_nonneg qq_le qq_rec n
      nlinarith
  have := extinctionVector_le_of_generatingMap_le hs (some 0)
  refine this.trans (le_of_eq ?_)
  simp [s, ell]
  norm_num

theorem atMostOneOutlet : prog.AtMostOneOutlet := by
  intro r x hx y hy
  cases x <;> cases y <;> simp_all [prog]

theorem not_hasChargeFloor : ¬ G.HasChargeFloor (charge 4) := by
  rintro ⟨c0, hc0, hle⟩
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hc0 (b := 4⁻¹) (by norm_num)
  have := hle (some n) (passP n)
  simp only [charge, passP] at this
  simp only [reduceCtorEq, if_false] at this
  exact absurd hn (not_lt.2 this)

theorem hasPerRuleChargeFloor : G.HasPerRuleChargeFloor (charge 4) := by
  intro v
  cases v with
  | none => exact ⟨2⁻¹, by norm_num, fun p => by simp [charge]⟩
  | some n =>
    refine ⟨min 2⁻¹ (4⁻¹ ^ n), lt_min (by norm_num) (by positivity), fun p => ?_⟩
    simp only [charge]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem ext_congr {V : Type*} {G1 G2 : CountableSkeleton V} (e : G1 = G2) (L1 : G1.ProperLaw)
    (L2 : G2.ProperLaw) (h : L1 ≍ L2) (v : V) :
    G1.extinctionVector L1.rows v = G2.extinctionVector L2.rows v := by
  subst e
  cases eq_of_heq h
  rfl

/-- **The run from `R_0` under the pricing output fails to reach the outlet with probability
at least `5/27`** at `c = 4`: the chain read from the law priced at the least fixed point. -/
theorem nonReturn_ge :
    IsPositiveLaw Q4 ∧
      ENNReal.ofReal (5 / 27) ≤ (prog.ofVertexLaw Q4).outcomeProb
        ((prog.ofVertexLaw Q4).pair (some 0) none) := by
  have hQ : IsPositiveLaw Q4 := solved4.isPositiveLaw_pricedLaw shares_unnormalized
  refine ⟨hQ, ?_⟩
  have h1 : (prog.ofVertexLaw Q4).AtMostOneOutlet := atMostOneOutlet
  have hext := ext_congr (vertexSkeleton_ofVertexLaw Q4 hQ) _ Q4 (vertexLaw_ofVertexLaw Q4 hQ)
    (some 0)
  have hsum := outcomeProb_pair_none_add_tsum_eq_one (𝔠 := prog.ofVertexLaw Q4) (some 0)
  rw [← extinctionVector_vertexLaw_eq_tsum_outcomeTotal h1, hext] at hsum
  have hle := extinction_le
  have hne : G.extinctionVector Q4.rows (some 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hone : ENNReal.ofReal (5 / 27) + ENNReal.ofReal (22 / 27) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine (ENNReal.add_le_add_iff_right hne).1 ?_
  calc ENNReal.ofReal (5 / 27) + G.extinctionVector Q4.rows (some 0)
      ≤ ENNReal.ofReal (5 / 27) + ENNReal.ofReal (22 / 27) := by gcongr
    _ = 1 := hone
    _ = _ := hsum.symm

/-- **A recursive program needs a charge floor** (the pass/stop chain at `c = 4`, one outlet): the
program has at most one outlet, is productive, its charge has a per-rule floor and no charge floor,
its least fixed point is `1/2` at the outlet and at most `4·4^{-n}` at `R_n`, the law priced at it
is strictly positive, and the chain read from that law fails to return from `R_0` with probability
at least `5/27`. -/
theorem program_needs_floor :
    prog.AtMostOneOutlet ∧ G.Productive ∧ G.IsShareProfile shares ∧
    G.HasPerRuleChargeFloor (charge 4) ∧ ¬ G.HasChargeFloor (charge 4) ∧
    G.chargedLfp (charge 4) shares none = 2⁻¹ ∧
    (∀ n, G.chargedLfp (charge 4) shares (some n) ≤ ENNReal.ofReal (4 * (1 / 4) ^ n)) ∧
    IsPositiveLaw Q4 ∧
    ENNReal.ofReal (5 / 27) ≤ (prog.ofVertexLaw Q4).outcomeProb
      ((prog.ofVertexLaw Q4).pair (some 0) none) :=
  ⟨atMostOneOutlet, productive, isShareProfile_shares, hasPerRuleChargeFloor, not_hasChargeFloor,
    (chargedLfp_eq 4).1, fun n => by
      rw [X_some]; exact ENNReal.ofReal_le_ofReal (qq_le n), nonReturn_ge⟩

end FloorlessProgram

end RecursiveMarkovChain

end PricedGrammars

end
