/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# Without a charge floor the grow grammars tend to the greatest fixed point

On a productive countable skeleton with a charge floor, at a share profile, the least fixed points
of the grow grammars at the root copy `(s, 0)` tend to the solved charge `Γ̄_sp(s)`
(`CountableSkeleton.tendsto_chargedLfp_growGrammar`). Without a floor the limit need not exist
(`CountableSkeleton.OscillatingGrowWitness.not_tendsto_chargedLfp_growGrammar_zero`); where the
infimum of the production charge is positive at each rule, a limit lies between the least fixed
point and the greatest fixed point of the charged operator. This witness shows that it can be the
greatest fixed point `x^⊤`. The skeleton is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}`
(`bs ≥ 1`) at the equal shares `1/2`, with `γ(a) = 1` and the pass production of `R_n` charged
`c^{−n}`, `c > 0` (`SolvedChargeContinuumWitness.passChain`, `passCharge`, `halfShares`): it is
productive and has no charge floor for `c > 1`. Every rule has productive depth one, so the grow
grammar at the cap `1 + K` keeps at its copy `(R_n, 0)` the full row `K` levels down and the
terminal production alone at the last level. Its least fixed point at `(R_n, 0)` is `Φ^K(1)(R_n)`,
`Φ` the charged operator of the chain. On `[1, 2]` the real pricing step at `R_n` maps into `[1, 2]`
and halves distances, so `Φ^K(1)` and `x^⊤ = Φ^K(x^⊤)` differ by at most `2^{−K}` at every rule. The
grow values increase to `x^⊤`, the grow rows tend to the rows of the pricing at `x^⊤`, and for
`c > 2bs` that limit lies strictly above the least fixed point at every rule.

## Main results

* `depth_passChain`, `isGrowKept_of_two_le`, `not_isGrowKept_one_true` — every rule has productive
  depth one; from the second level on every production is kept, at the first level only `a`
  (`bs ≥ 1`).
* `growValue_succ_eq_iterate` — at every `c` and `bs ≥ 1` the grow value at level `j + 1` is
  `Φ^j(1)`.
* `chargedLfp_growGrammar_passChain` — the least fixed point of the grow grammar at the cap
  `depth s + K`, at the copy `(s, 0)`, is `Φ^K(1)(s)` (`bs ≥ 1`).
* `realStep_sub_le_of_one_le`, `realBack_sub_le_of_one_le` — with `bs ≥ 1` references the real
  pricing step halves distances on `[1, ∞)`, so `j` backward steps shrink them by `2^j`.
* `tendsto_iterate_one_gfp` — at every `c > 0` and `bs ≥ 1`, `Φ^K(1)` tends to the greatest fixed
  point at every rule.
* `growGrammar_limit_gfp` — at every `c > 0` and `bs ≥ 1`, at every rule `s`: the least fixed points
  of the grow grammars at `(s, 0)` increase with the cap and tend to `x^⊤(s)`, which is the infimum
  of the iterates from `∞`; the grow rows tend to the rows of the pricing at `x^⊤`.
* `chargedLfp_lt_gfp` — at `c > 2bs`, `bs ≥ 1`: `Γ̄(R_n) < x^⊤(R_n)` at every rule.

## Modeling decisions

* **The grow grammar is the shipped one** (`CountableSkeleton.growGrammar` at KEEP shares,
  `CountableSkeleton.growShares`), read at the cap `depth s + K` so that `(s, 0)` is a copy; its
  rows are stated at the level `n` as in `CountableSkeleton.growGrammar_limit_law`
  (`growKeptShares · growValue (n + 1) / prodCharge (growValue n)`), which are the grow grammar's
  rows by `CountableSkeleton.pricingOutput_growGrammar_eq_growLevelRows`.
* **The contraction is read in `ℝ`** through `SolvedChargeContinuumWitness.realStep` and
  `SolvedChargeContinuumWitness.realBack`; the values are carried back to `ℝ≥0∞` by `ofReal`.
* The general number `bs ≥ 1` of references is kept throughout; `realStep_sub_le_of_one_le`,
  `realBack_sub_le_of_one_le` and `tendsto_iterate_one_gfp` contain the one-reference forms
  `SolvedChargeContinuumWitness.realStep_sub_le`, `SolvedChargeContinuumWitness.realBack_sub_le`
  and the second half of `SolvedChargeContinuumWitness.tendsto_realBack_toReal_gfp`.

## Scope

This module is a witness: one hand-built family of chain grammars with infinitely many rules, `bs ≥
1` and `c > 0` (the strict gap at `c > 2bs`). It does not say what the grow limit is on other
skeletons without a floor (it can lie strictly between the two fixed points,
`CountableSkeleton.VanishingStopGrowWitness.growLimit_strictly_between`), and it
says nothing about the law of the exact depth limits, about the total-variation limit of the grow
laws or about their expected charges.

## Tags

witness, countable skeleton, chain grammar, grow grammar, depth limit, greatest fixed point,
contraction, no charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0} {bs : ℕ}

/-! ### The kept productions -/

/-- Every rule of the pass/stop chain has productive depth one: `a` is terminal. -/
theorem depth_passChain (n : ℕ) : (passChain bs).depth n = 1 :=
  le_antisymm ((passChain bs).depth_le ⟨false, fun S hS => absurd (by simp) hS⟩)
    ((passChain bs).depth_pos (productive_passChain n))

/-- The terminal production of every rule of the pass/stop chain is kept at every level. -/
theorem isGrowKept_false (k n : ℕ) : (passChain bs).IsGrowKept k (R := n) false :=
  fun _ hS => absurd (by simp) hS

/-- From the second level on every production of the pass/stop chain is kept. -/
theorem isGrowKept_of_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (b : Bool) :
    (passChain bs).IsGrowKept k (R := n) b := fun S _ =>
  ⟨productive_passChain S, by rw [depth_passChain]; omega⟩

/-- At the first level the pass production of the pass/stop chain, with `bs ≥ 1` references, is not
kept. -/
theorem not_isGrowKept_one_true (hbs : bs ≠ 0) (n : ℕ) :
    ¬ (passChain bs).IsGrowKept 1 (R := n) true := fun h => by
  have := (h (n + 1) (by simp [hbs])).2
  rw [depth_passChain] at this
  omega

/-- From the second level on the rescaled kept shares of the pass/stop chain at the equal shares
`1/2` are the equal shares. -/
theorem growKeptShares_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (passChain bs).growKeptShares halfShares k = halfShares := by
  funext n b
  have hmem : ∀ b : Bool, b ∈ {p | (passChain bs).IsGrowKept k (R := n) p} :=
    fun b => isGrowKept_of_two_le hk n b
  have hS : (passChain bs).shareScale ((passChain bs).keptShares halfShares
      fun _ => {p | (passChain bs).IsGrowKept k p}) n = 1 := by
    rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool, keptShares_apply, keptShares_apply, Set.indicator_of_mem (hmem false),
      Set.indicator_of_mem (hmem true)]
    exact ENNReal.inv_two_add_inv_two
  rw [growKeptShares, hS, div_one, keptShares_apply, Set.indicator_of_mem (hmem b)]

/-- The grow value at the first level is `1` at every rule (`bs ≥ 1`). Here the chain is the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of
`R_n` charged `c^{−n}`, for any `c ≥ 0` (the charge `passCharge c`). -/
theorem growValue_one (hbs : bs ≠ 0) :
    (passChain bs).growValue (passCharge c) halfShares 1 = 1 := by
  funext n
  have h1 : {p | (passChain bs).IsGrowKept 1 (R := n) p}.indicator (halfShares n) false = 2⁻¹ :=
    Set.indicator_of_mem (isGrowKept_false 1 n) _
  have h2 : {p | (passChain bs).IsGrowKept 1 (R := n) p}.indicator (halfShares n) true = 0 :=
    Set.indicator_of_notMem (not_isGrowKept_one_true hbs n) _
  have hS : (passChain bs).shareScale ((passChain bs).keptShares halfShares
      fun _ => {p | (passChain bs).IsGrowKept 1 p}) n = 2⁻¹ := by
    rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool, keptShares_apply, keptShares_apply, h1, h2, add_zero]
  have hf : (passChain bs).growKeptShares halfShares 1 n false = 1 := by
    rw [growKeptShares, hS, keptShares_apply, h1]
    exact ENNReal.div_self (by simp) (by simp)
  have ht : (passChain bs).growKeptShares halfShares 1 n true = 0 := by
    rw [growKeptShares, hS, keptShares_apply, h2, ENNReal.zero_div]
  rw [growValue_succ, chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, zero_add, hf, ht]
  simp [passCharge]

/-- **The grow values are the iterates from `1`**: at level `j + 1` the grow value is `Φ^j(1)`, `Φ`
the charged operator of the chain at the equal shares (`bs ≥ 1`). Here the chain is the pass/stop
chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of `R_n`
charged `c^{−n}`, for any `c ≥ 0` (the charge `passCharge c`). -/
theorem growValue_succ_eq_iterate (hbs : bs ≠ 0) (j : ℕ) :
    (passChain bs).growValue (passCharge c) halfShares (j + 1) =
      (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[j] 1 := by
  induction j with
  | zero => exact growValue_one hbs
  | succ j ih =>
    rw [growValue_succ, growKeptShares_of_two_le (by omega), ih, Function.iterate_succ_apply']

/-- **The grow grammar's least fixed point at the root copy** of a rule `s`: at the cap
`depth s + K`, at the copy `(s, 0)`, it is `Φ^K(1)(s)`, `Φ` the charged operator of the chain
(`bs ≥ 1`). Here the chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`,
the stop charged `1` and the pass of `R_n` charged `c^{−n}`, for any `c ≥ 0` (the charge
`passCharge c`). -/
theorem chargedLfp_growGrammar_passChain (hbs : bs ≠ 0) (s K : ℕ) :
    ((passChain bs).growGrammar ((passChain bs).depth s + K)).chargedLfp
        ((passChain bs).growCharge ((passChain bs).depth s + K) (passCharge c))
        ((passChain bs).growShares ((passChain bs).depth s + K) halfShares)
        ⟨(s, 0), productive_passChain s, Nat.add_le_add_left (Nat.zero_le K) _⟩ =
      (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[K] 1 s := by
  rw [chargedLfp_growGrammar]
  simp only [depth_passChain, Nat.sub_zero]
  rw [add_comm, growValue_succ_eq_iterate hbs]

/-! ### The real pricing step contracts on `[1, ∞)` -/

theorem one_le_realStep_of_one_le {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (n : ℕ) {t : ℝ}
    (ht : 1 ≤ t) : 1 ≤ realStep c b n t := by
  unfold realStep
  have hε : 0 ≤ (c⁻¹) ^ n := by positivity
  have hu : 1 ≤ (c⁻¹) ^ n + b * t := by nlinarith
  rw [one_le_inv_iff₀]
  refine ⟨by positivity, ?_⟩
  have : (1 / 2) / ((c⁻¹) ^ n + b * t) ≤ 1 / 2 := div_le_self (by norm_num) hu
  linarith

/-- **The real pricing step halves distances on `[1, ∞)`** with `b ≥ 1` references, at `c > 0`. -/
theorem realStep_sub_le_of_one_le {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (n : ℕ) {s t : ℝ}
    (ht : 1 ≤ t) (hts : t ≤ s) : realStep c b n s - realStep c b n t ≤ (s - t) / 2 := by
  have hε : 0 ≤ (c⁻¹) ^ n := by positivity
  have key : ∀ r, 1 ≤ r → realStep c b n r = 2 * ((c⁻¹) ^ n + b * r) / ((c⁻¹) ^ n + b * r + 1) := by
    intro r hr
    unfold realStep
    have : 0 < (c⁻¹) ^ n + b * r := by nlinarith
    field_simp
  set ε := (c⁻¹) ^ n
  have hut : b ≤ ε + b * t := by nlinarith
  have hus : ε + b * t ≤ ε + b * s := by nlinarith
  have ht1 : 0 < ε + b * t + 1 := by linarith
  have hs1 : 0 < ε + b * s + 1 := by linarith
  rw [key s (ht.trans hts), key t ht, div_sub_div _ _ hs1.ne' ht1.ne',
    div_le_div_iff₀ (mul_pos hs1 ht1) (by norm_num)]
  have hP : 4 * b ≤ (ε + b * s + 1) * (ε + b * t + 1) := by nlinarith
  have hst : 0 ≤ s - t := sub_nonneg.mpr hts
  have : (2 * (ε + b * s) * (ε + b * t + 1) - (ε + b * s + 1) * (2 * (ε + b * t))) =
      2 * b * (s - t) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hP hst]

theorem one_le_realBack_of_one_le {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (j : ℕ) :
    ∀ n {t : ℝ}, 1 ≤ t → 1 ≤ realBack c b n j t := by
  induction j with
  | zero => intro n t ht; exact ht
  | succ j ih => intro n t ht; exact one_le_realStep_of_one_le hc hb n (ih (n + 1) ht)

/-- `j` real pricing steps backward shrink distances on `[1, ∞)` by `2^j` (`b ≥ 1`, `c > 0`). -/
theorem realBack_sub_le_of_one_le {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (j : ℕ) :
    ∀ n {s t : ℝ}, 1 ≤ t → t ≤ s → realBack c b n j s - realBack c b n j t ≤ (s - t) / 2 ^ j := by
  induction j with
  | zero => intro n s t _ _; simp [realBack]
  | succ j ih =>
    intro n s t ht hts
    have h1 := one_le_realBack_of_one_le hc hb j (n + 1) ht
    have h2 := realBack_mono hc (zero_le_one.trans hb) j (n + 1) (zero_le_one.trans ht) hts
    have h3 := ih (n + 1) ht hts
    have h4 := realStep_sub_le_of_one_le hc hb n h1 h2
    change realStep c b n _ - realStep c b n _ ≤ _
    rw [pow_succ, ← div_div]
    linarith

/-! ### The iterates from `1` tend to the greatest fixed point -/

/-- The iterates from `1` in real numbers: `Φ^j(1)(R_n)` is `j` real steps backward from `1`. Here
`c > 0` and `Φ` is the charged operator of the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the
shares `1/2`, the stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem iterate_one_apply (hc : c ≠ 0) (j : ℕ) :
    ∀ n, (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[j] 1 n =
      ENNReal.ofReal (realBack c bs n j 1) := by
  have hcpos : (0 : ℝ) < c := by positivity
  induction j with
  | zero => intro n; simp [realBack]
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply', chargedPhiAtShares_ofReal hc _
      (realBack_nonneg hcpos (Nat.cast_nonneg bs) j (n + 1) zero_le_one) n (ih (n + 1))]
    rfl

/-- **The iterates from `1` tend to the greatest fixed point** at every rule, at every `c > 0` and
`bs ≥ 1`. The iterated operator is that of the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the
shares `1/2`, the stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem tendsto_iterate_one_gfp (hc : c ≠ 0) (hbs : bs ≠ 0) (n : ℕ) :
    Tendsto (fun j => (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[j] 1 n)
      atTop (𝓝 (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp n)) := by
  have hcpos : (0 : ℝ) < c := by positivity
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hx := isSolvedCharge_greatest (bs := bs) hc
  set x := ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp
  have hlo : ∀ j, 1 ≤ (x (n + j)).toReal := fun j => by
    have h := le_gfp hc hbs (n + j)
    have h1 : (1 : ℝ) ≤ (2 * bs - 1) / bs := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans ((ENNReal.ofReal_le_iff_le_toReal (hx.ne_top (n + j))).mp h)
  have hhi : ∀ j, (x (n + j)).toReal ≤ 2 := fun j => by
    rw [toReal_eq hc hx (n + j)]
    exact realStep_le_two hcpos (Nat.cast_nonneg bs) (n + j) ENNReal.toReal_nonneg
  have hd : ∀ j, (x n).toReal - realBack c bs n j 1 ≤ (1 / 2) ^ j := fun j => by
    rw [toReal_eq_realBack hc hx j n]
    have := realBack_sub_le_of_one_le hcpos hb j n le_rfl (hlo j)
    rw [one_div_pow]
    calc _ ≤ ((x (n + j)).toReal - 1) / 2 ^ j := this
      _ ≤ 1 / 2 ^ j := by gcongr; linarith [hhi j]
  have hle : ∀ j, realBack c bs n j 1 ≤ (x n).toReal := fun j => by
    rw [toReal_eq_realBack hc hx j n]
    exact realBack_mono hcpos (Nat.cast_nonneg bs) j n zero_le_one (hlo j)
  have hz : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun k : ℕ => (x n).toReal - (1 / 2) ^ k) atTop (𝓝 (x n).toReal) := by
    simpa using tendsto_const_nhds.sub hz
  have hr : Tendsto (fun j => realBack c bs n j 1) atTop (𝓝 (x n).toReal) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => by linarith [hd j]) hle
  have h := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_toReal (hx.ne_top n)] at h
  exact h.congr fun j => (iterate_one_apply hc j n).symm

/-! ### The limit of the grow grammars -/

/-- **On the pass/stop chains the grow grammars tend to the greatest fixed point**: at every `c > 0`
and `bs ≥ 1`, at every rule `s`, the least fixed points of the grow grammars at `(s, 0)` increase
with the cap and tend to `x^⊤(s)`, `x^⊤` the greatest fixed point, which is the infimum of the
iterates from `∞` at `s`; the grow rows tend to the rows of the pricing at `x^⊤`. The chain is the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of
`R_n` charged `c^{−n}`. -/
theorem growGrammar_limit_gfp (hc : c ≠ 0) (hbs : bs ≠ 0) (s : ℕ) :
    Monotone (fun K => ((passChain bs).growGrammar ((passChain bs).depth s + K)).chargedLfp
        ((passChain bs).growCharge ((passChain bs).depth s + K) (passCharge c))
        ((passChain bs).growShares ((passChain bs).depth s + K) halfShares)
        ⟨(s, 0), productive_passChain s, Nat.add_le_add_left (Nat.zero_le K) _⟩) ∧
    Tendsto (fun K => ((passChain bs).growGrammar ((passChain bs).depth s + K)).chargedLfp
        ((passChain bs).growCharge ((passChain bs).depth s + K) (passCharge c))
        ((passChain bs).growShares ((passChain bs).depth s + K) halfShares)
        ⟨(s, 0), productive_passChain s, Nat.add_le_add_left (Nat.zero_le K) _⟩) atTop
      (𝓝 (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp s)) ∧
    ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp s =
      ⨅ n, (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[n] ⊤ s ∧
    ∀ (R : ℕ) (p : (passChain bs).Production R),
      Tendsto (fun n => (passChain bs).growKeptShares halfShares (n + 1) R p *
          (passChain bs).growValue (passCharge c) halfShares (n + 1) R /
          (passChain bs).prodCharge (passCharge c)
            ((passChain bs).growValue (passCharge c) halfShares n) p) atTop
        (𝓝 ((passChain bs).pricingOutput (passCharge c) halfShares
          ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp R p)) := by
  have hcpos : (0 : ℝ) < c := by positivity
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  set Φ := (passChain bs).chargedPhiAtShares (passCharge c) halfShares
  have hx := isSolvedCharge_greatest (bs := bs) hc
  have h1 : (1 : ℕ → ℝ≥0∞) ≤ Φ 1 := fun n => by
    have := iterate_one_apply (bs := bs) hc 1 n
    rw [Function.iterate_one] at this
    rw [this, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_realStep_of_one_le hcpos hb n le_rfl)
  refine ⟨fun K L hKL => ?_, ?_, ?_, fun R p => ?_⟩
  · simp only [chargedLfp_growGrammar_passChain hbs]
    exact Φ.monotone.monotone_iterate_of_le_map h1 hKL s
  · simp only [chargedLfp_growGrammar_passChain hbs]
    exact tendsto_iterate_one_gfp hc hbs s
  · rw [gfp_eq_iInf_iterate_top]
    exact iInf_apply
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp (disch := omega) only [growKeptShares_of_two_le, growValue_succ_eq_iterate hbs,
      chain_prodCharge, chain_pricingOutput_apply]
    have hA := (tendsto_iterate_one_gfp hc hbs R).comp (tendsto_add_atTop_nat 1)
    have hB := tendsto_iterate_one_gfp hc hbs (R + 1)
    have hh : halfShares R p ≠ ⊤ := by simp [halfShares]
    refine ENNReal.Tendsto.div (ENNReal.Tendsto.const_mul hA (Or.inr hh)) (Or.inr ?_)
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hB
        (Or.inr (ENNReal.natCast_ne_top _)))) (Or.inr ?_)
    · exact (add_pos_of_pos_of_nonneg (by exact_mod_cast passCharge_pos hc R p) zero_le).ne'
    · exact ENNReal.mul_ne_top hh (hx.ne_top R)

/-- **The gap at every rule**: at `c > 2bs`, `bs ≥ 1`, the least fixed point lies strictly below the
greatest at every rule `R_n`. The chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the
shares `1/2`, the stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem chargedLfp_lt_gfp (hc : 2 * bs < c) (hbs : bs ≠ 0) (n : ℕ) :
    (passChain bs).chargedLfp (passCharge c) halfShares n <
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp n := by
  set Φ := (passChain bs).chargedPhiAtShares (passCharge c) halfShares
  change Φ.lfp n < Φ.gfp n
  induction n with
  | zero => exact chargedLfp_zero_lt_gfp_zero hc hbs
  | succ n ih =>
    refine lt_of_le_of_ne (Φ.lfp_le_gfp (n + 1)) fun h => ih.ne ?_
    have hl := congrFun (OrderHom.map_lfp Φ) n
    have hg := congrFun (OrderHom.map_gfp Φ) n
    rw [chain_chargedPhiAtShares_apply] at hl hg
    rw [← hl, ← hg, h]

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

end
