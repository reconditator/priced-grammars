/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableEnumeratedFloorCodeWitness
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Analysis.ENNRealTail
import PricedGrammars.Countable.RuleTruncationProductive
import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness

/-!
# A solved charge that is the only one and is not computable

Under the positive rule floor alone a solved charge can be the only one while its value at a rule is
not a computable real. The witness has one production per rule, at share one, so the pricing
equation is linear. Program `n` is given a chain of rules whose charges sum to `2^{-(n+1)}` times
`2`, or `3` where the program halts; one more chain collects these sums. A chain alone would leave a
free constant. Here every chain is followed by another that references it at every step, whose value
is finite only if the free constant is zero, and that chain by another, without end. No rule is
productive, so the rule truncations are infinite at every rule and their limit is not the solved
charge.

## Main definitions

* `CountableSkeleton.ChainTowerWitness.tower` — the skeleton on the rules `(i, j, k)`: tower `i`,
  chain `j`, position `k`.
* `CountableSkeleton.ChainTowerWitness.charge` — its charge, read from the halting of the programs.

## Main results

* `CountableSkeleton.ChainTowerWitness.eq_chargedLfp_of_isSolvedCharge` — the least fixed point is
  the only solved charge.
* `CountableSkeleton.ChainTowerWitness.chargedLfp_zero` — its value at the first rule is `4` plus
  the sum of `2^{-(n+1)}` over the programs `n` that halt on input `0`.
* `CountableSkeleton.ChainTowerWitness.unique_solvedCharge_not_isComputable` — the witness.

## Modeling decisions

* **One real number is a family over `Unit`**: "not computable" is `¬ ENNReal.IsComputable` of the
  constant family.
* **Program `n`** is the code `Denumerable.ofNat Code n`, run on input `0`.

## Scope

* The charge has no floor. No rule is productive
  (`CountableSkeleton.ChainTowerWitness.not_isProductive`).

## Tags

countable skeleton, computable presentation, solved charge, uniqueness, rule truncation, halting
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainTowerWitness

open HaltingChainWitness (halted halted_mono exists_halted_iff)

open EnumeratedFloorCodeWitness (firstHalt computable₂_firstHalt)

/-- Program `n`. -/
def program (n : ℕ) : Code := Denumerable.ofNat Code n

/-- **The references** of the rule `(i, j, k)`: the next rule `(i, j, k+1)` of its chain, and, for
`j ≥ 1`, the rule `(i, j-1, k)` of the chain before; for `i = j = 0` the head `(k+1, 0, 0)` of the
next tower. -/
def refs (R : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (R.1, R.2.1, R.2.2 + 1) ::
    if R.2.1 = 0 then (if R.1 = 0 then [(R.2.2 + 1, 0, 0)] else []) else [(R.1, R.2.1 - 1, R.2.2)]

/-- **The tower of chains**: one production at every rule. -/
abbrev tower : CountableSkeleton (ℕ × ℕ × ℕ) where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := ((refs R).map fun S ↦ Finsupp.single S 1).sum

/-- The reference lists of the tower are primitive recursive. -/
theorem primrec_refs : Primrec refs := by
  have hi : Primrec fun R : ℕ × ℕ × ℕ => R.1 := Primrec.fst
  have hj : Primrec fun R : ℕ × ℕ × ℕ => R.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun R : ℕ × ℕ × ℕ => R.2.2 := Primrec.snd.comp Primrec.snd
  have hnil : Primrec fun _ : ℕ × ℕ × ℕ => ([] : List (ℕ × ℕ × ℕ)) := Primrec.const _
  exact Primrec.list_cons.comp (hi.pair (hj.pair (Primrec.succ.comp hk)))
    (Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0))
        (Primrec.list_cons.comp ((Primrec.succ.comp hk).pair (Primrec.const (0, 0))) hnil) hnil)
      (Primrec.list_cons.comp
        (hi.pair ((Primrec.nat_sub.comp hj (Primrec.const 1)).pair hk)) hnil))

/-- The computable presentation of the tower of chains. -/
def presentation : ComputablePresentation fun _ : Unit ↦ tower where
  refLists _ R := [refs R]
  computable_rows := (Primrec.list_cons.comp (primrec_refs.comp Primrec.snd)
    (Primrec.const [])).to_comp.to₂
  prodEquiv _ _ := Equiv.ofUnique Unit (Fin 1)
  mult_eq _ _ _ := rfl

/-- **The charge** of the production of `(i, j, k)`: `2^{-(i+k)}`, with `2^{-i}` more at the rule
`(n + 1, 0, k)` where program `n` first halts at step `k`. -/
def charge : ∀ R, tower.Production R → ℝ≥0 := fun R _ =>
  2⁻¹ ^ (R.1 + R.2.2) +
    if (decide (R.2.1 = 0) && decide (R.1 ≠ 0) && firstHalt (program (R.1 - 1)) R.2.2) = true then
      2⁻¹ ^ R.1 else 0

/-- Share one on every production. -/
def shares : ∀ R, tower.Production R → ℝ≥0∞ := fun _ _ => 1

/-- The charge in `[0, ∞]`. -/
def chargeAt (i j k : ℕ) : ℝ≥0∞ := charge (i, j, k) ()

/-- The charge in `[0, ∞]`, written out. -/
theorem chargeAt_eq (i j k : ℕ) : chargeAt i j k = 2⁻¹ ^ (i + k) +
    if (decide (j = 0) && decide (i ≠ 0) && firstHalt (program (i - 1)) k) = true then
      2⁻¹ ^ i else 0 := by
  simp only [chargeAt, charge]
  split_ifs <;> simp [ENNReal.inv_pow]

/-- The charge at `(i, j, k)` with `j ≥ 1` is `2^{-(i+k)}`. -/
theorem chargeAt_succ_chain (i j k : ℕ) : chargeAt i (j + 1) k = 2⁻¹ ^ (i + k) := by
  simp [chargeAt_eq]

/-- The charge at `(0, 0, k)` is `2^{-k}`. -/
theorem chargeAt_zero_tower (k : ℕ) : chargeAt 0 0 k = 2⁻¹ ^ k := by simp [chargeAt_eq]

/-- The charge at `(n + 1, 0, k)` is `2^{-(n+1)}` times `2^{-k}`, plus one where program `n` first
halts at step `k`. -/
theorem chargeAt_program (n k : ℕ) : chargeAt (n + 1) 0 k =
    2⁻¹ ^ (n + 1) * (2⁻¹ ^ k + if firstHalt (program n) k = true then 1 else 0) := by
  rw [chargeAt_eq, pow_add, mul_add]
  simp

/-- The charge is positive. -/
theorem isPositiveCharge_charge : tower.IsPositiveCharge charge := fun R _ =>
  add_pos_of_pos_of_nonneg (by positivity) zero_le

/-- Share one on the one production of every rule is a share profile. -/
theorem isShareProfile_shares : tower.IsShareProfile shares :=
  ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => by
    rw [shareScale_apply]
    exact (tsum_fintype _).trans (by simp [shares])⟩

/-- The positive rule floor holds. -/
theorem hasPositiveRuleFloor : tower.HasPositiveRuleFloor charge shares := fun R => by
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.div_ne_top ENNReal.one_ne_top
    (ENNReal.coe_ne_zero.mpr (isPositiveCharge_charge R p).ne')

/-- **The pricing equation is linear**: the operator adds the charge and the values of the
references. -/
theorem chargedPhiAtShares_eq (x : ℕ × ℕ × ℕ → ℝ≥0∞) (i j k : ℕ) :
    tower.chargedPhiAtShares charge shares x (i, j, k) =
      chargeAt i j k + ((refs (i, j, k)).map x).sum := by
  rw [chargedPhiAtShares_apply]
  refine (congrArg _ (tsum_fintype _)).trans ?_
  have h := presentation.prodCharge_eq (a := ()) (R := (i, j, k)) (charge) x ()
  simp only [Finset.univ_unique, Finset.sum_singleton, shares, one_div, inv_inv]
  exact h

/-- The charged operator at `(n + 1, 0, k)`: the charge plus the value at the next rule of
the chain. -/
theorem phi_program (x : ℕ × ℕ × ℕ → ℝ≥0∞) (n k : ℕ) :
    tower.chargedPhiAtShares charge shares x (n + 1, 0, k) =
      chargeAt (n + 1) 0 k + x (n + 1, 0, k + 1) := by
  rw [chargedPhiAtShares_eq]
  simp [refs]

/-- The charged operator at `(0, 0, k)`: the charge plus the values at `(0, 0, k + 1)` and at
`(k + 1, 0, 0)`. -/
theorem phi_zero (x : ℕ × ℕ × ℕ → ℝ≥0∞) (k : ℕ) :
    tower.chargedPhiAtShares charge shares x (0, 0, k) =
      chargeAt 0 0 k + (x (0, 0, k + 1) + x (k + 1, 0, 0)) := by
  rw [chargedPhiAtShares_eq]
  simp [refs]

/-- The charged operator at `(i, j + 1, k)`: the charge plus the values at `(i, j + 1, k + 1)` and
at `(i, j, k)`. -/
theorem phi_succ (x : ℕ × ℕ × ℕ → ℝ≥0∞) (i j k : ℕ) :
    tower.chargedPhiAtShares charge shares x (i, j + 1, k) =
      chargeAt i (j + 1) k + (x (i, j + 1, k + 1) + x (i, j, k)) := by
  rw [chargedPhiAtShares_eq]
  simp [refs]

/-! ### Uniqueness -/

/-- **A finite chain that references another at every step makes its constant vanish.** -/
theorem eq_zero_of_chain {u v : ℕ → ℝ≥0∞} (hu : ∀ k, u k = u (k + 1) + v k)
    (hv : ∀ k, v k = v (k + 1)) (hfin : u 0 ≠ ⊤) (k : ℕ) : v k = 0 := by
  have hc : ∀ k, v k = v 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← hv, ih]
  have hn : ∀ n : ℕ, u 0 = u n + n * v 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hu n, hc n]
      push_cast
      ring
  rw [hc]
  by_contra h0
  obtain ⟨n, hlt⟩ := ENNReal.exists_nat_mul_gt h0 hfin
  exact absurd hlt (not_lt.mpr ((hn n).symm ▸ le_add_self))

/-- **The least fixed point is the only solved charge.** -/
theorem eq_chargedLfp_of_isSolvedCharge {z : ℕ × ℕ × ℕ → ℝ≥0∞}
    (hz : tower.IsSolvedCharge charge shares z) : z = tower.chargedLfp charge shares := by
  set x := tower.chargedLfp charge shares with hx
  have hle : x ≤ z := chargedLfp_le_of_isSupersolution hz.fixed.le
  have hxt : ∀ R, x R ≠ ⊤ := fun R => ne_top_of_le_ne_top (hz.ne_top R) (hle R)
  have hxf : tower.chargedPhiAtShares charge shares x = x := chargedPhiAtShares_chargedLfp _ _
  set d : ℕ × ℕ × ℕ → ℝ≥0∞ := fun R => z R - x R with hd
  have hzd : ∀ R, z R = x R + d R := fun R => (add_tsub_cancel_of_le (hle R)).symm
  have hdt : ∀ R, d R ≠ ⊤ := fun R => ENNReal.sub_ne_top (hz.ne_top R)
  have hct : ∀ i j k, chargeAt i j k ≠ ⊤ := fun _ _ _ => ENNReal.coe_ne_top
  have h0 : ∀ n k, d (n + 1, 0, k) = d (n + 1, 0, k + 1) := fun n k => by
    have h1 := congrFun hz.fixed (n + 1, 0, k)
    have h2 := congrFun hxf (n + 1, 0, k)
    rw [phi_program] at h1 h2
    rw [hzd, hzd (n + 1, 0, k), ← h2, ← add_assoc] at h1
    exact ((ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨hct _ _ _, hxt _⟩)).mp h1).symm
  have h1 : ∀ i j k, d (i, j + 1, k) = d (i, j + 1, k + 1) + d (i, j, k) := fun i j k => by
    have h1 := congrFun hz.fixed (i, j + 1, k)
    have h2 := congrFun hxf (i, j + 1, k)
    rw [phi_succ] at h1 h2
    rw [hzd, hzd (i, j, k), hzd (i, j + 1, k), ← h2, add_add_add_comm, ← add_assoc] at h1
    exact ((ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨hct _ _ _,
      ENNReal.add_ne_top.mpr ⟨hxt _, hxt _⟩⟩)).mp h1).symm
  have h2 : ∀ k, d (0, 0, k) = d (0, 0, k + 1) + d (k + 1, 0, 0) := fun k => by
    have h1 := congrFun hz.fixed (0, 0, k)
    have h2 := congrFun hxf (0, 0, k)
    rw [phi_zero] at h1 h2
    rw [hzd, hzd (k + 1, 0, 0), hzd (0, 0, k), ← h2, add_add_add_comm, ← add_assoc] at h1
    exact ((ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨hct _ _ _,
      ENNReal.add_ne_top.mpr ⟨hxt _, hxt _⟩⟩)).mp h1).symm
  -- a tower whose first chain is constant vanishes
  have key : ∀ i, (∀ k, d (i, 0, k) = d (i, 0, k + 1)) → ∀ j k, d (i, j, k) = 0 := by
    intro i hi j
    induction j with
    | zero => exact eq_zero_of_chain (u := fun k => d (i, 1, k)) (h1 i 0) hi (hdt _)
    | succ j ih =>
      exact eq_zero_of_chain (u := fun k => d (i, j + 2, k)) (h1 i (j + 1))
        (fun k => by rw [h1 i j k, ih k, add_zero]) (hdt _)
  have hprog : ∀ n j k, d (n + 1, j, k) = 0 := fun n => key (n + 1) (h0 n)
  have hzero : ∀ j k, d (0, j, k) = 0 :=
    key 0 fun k => by rw [h2 k, hprog k 0 0, add_zero]
  funext R
  obtain ⟨i, j, k⟩ := R
  rw [hzd]
  cases i with
  | zero => rw [hzero, add_zero]
  | succ n => rw [hprog, add_zero]

/-! ### The solved charge -/

/-- The value of the first chains: the charges of the chain from the position on, with the heads of
the program towers for the tower `0`. -/
def baseValue (i k : ℕ) : ℝ≥0∞ :=
  ∑' l, (chargeAt i 0 (k + l) + if i = 0 then ∑' l', chargeAt (k + l + 1) 0 l' else 0)

/-- **The solution**: on every chain the sum of the charges from the position on and of the values
referenced on the chain before. -/
def solution (i : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, k => baseValue i k
  | j + 1, k => ∑' l, (chargeAt i (j + 1) (k + l) + solution i j (k + l))

/-- The solution is a fixed point. -/
theorem chargedPhiAtShares_solution :
    tower.chargedPhiAtShares charge shares (fun R => solution R.1 R.2.1 R.2.2) =
      fun R => solution R.1 R.2.1 R.2.2 := by
  funext R
  obtain ⟨i, j, k⟩ := R
  cases j with
  | zero =>
    cases i with
    | zero =>
      rw [phi_zero]
      have h : baseValue (k + 1) 0 = ∑' l', chargeAt (k + 1) 0 l' := by simp [baseValue]
      change _ + (baseValue 0 (k + 1) + baseValue (k + 1) 0) = baseValue 0 k
      rw [h]
      simp only [baseValue, if_true]
      rw [ENNReal.tsum_nat_add_eq_add_tsum
        (fun l => chargeAt 0 0 l + ∑' l', chargeAt (l + 1) 0 l') k]
      ring
    | succ n =>
      rw [phi_program]
      change _ + baseValue (n + 1) (k + 1) = baseValue (n + 1) k
      simp only [baseValue, Nat.succ_ne_zero, if_false, add_zero]
      exact (ENNReal.tsum_nat_add_eq_add_tsum (chargeAt (n + 1) 0) k).symm
  | succ j =>
    rw [phi_succ]
    change _ + (solution i (j + 1) (k + 1) + solution i j k) = solution i (j + 1) k
    simp only [solution]
    rw [ENNReal.tsum_nat_add_eq_add_tsum (fun l => chargeAt i (j + 1) l + solution i j l) k]
    ring

/-- The sum of `C · 2^{-(k+l)}` over `l` is `C · 2 · 2^{-k}`. -/
theorem tsum_half_pow (C : ℝ≥0∞) (k : ℕ) :
    ∑' l : ℕ, C * 2⁻¹ ^ (k + l) = C * 2 * 2⁻¹ ^ k := by
  simp only [pow_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

open Classical in
/-- The indicator of the first halting step sums to the indicator of halting. -/
theorem tsum_firstHalt (e : Code) :
    ∑' k, (if firstHalt e k = true then (1 : ℝ≥0∞) else 0) =
      if (e.eval 0).Dom then 1 else 0 := by
  split_ifs with he
  · obtain ⟨t, ht⟩ := EnumeratedFloorCodeWitness.exists_firstHalt he
    have hhalt : ∀ k, firstHalt e k = true → halted e 0 k = true := fun k hk => by
      unfold firstHalt at hk
      by_cases h0 : k = 0
      · subst h0
        simpa using hk
      · simp only [h0, decide_false, cond_false, Bool.and_eq_true] at hk
        exact hk.1
    rw [tsum_eq_single t fun k hk => ?_, if_pos ht]
    refine if_neg fun h => hk (le_antisymm ?_ ?_)
    · exact EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt t ht) h
    · exact EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt k h) ht
  · simp [EnumeratedFloorCodeWitness.firstHalt_eq_false he]

open Classical in
/-- **The charges of the first chain of program `n`** sum to `2^{-(n+1)}` times `3` where the
program halts on input `0` and `2` where it does not. -/
theorem tsum_chargeAt_program (n : ℕ) : ∑' k, chargeAt (n + 1) 0 k =
    2⁻¹ ^ (n + 1) * (2 + if ((program n).eval 0).Dom then 1 else 0) := by
  simp only [chargeAt_program]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_firstHalt, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]

/-- Off the chains of the programs the charge at `(i, j, k)` is at most `2^{-k}`. -/
theorem chargeAt_le_pow (i j k : ℕ) (h : j ≠ 0 ∨ i = 0) : chargeAt i j k ≤ 2⁻¹ ^ k := by
  have hle : (2⁻¹ : ℝ≥0∞) ^ (i + k) ≤ 2⁻¹ ^ k :=
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr one_le_two) (Nat.le_add_left _ _)
  rw [chargeAt_eq, if_neg (by rcases h with h | h <;> simp [h]), add_zero]
  exact hle

/-- The values of the first chains are at most `C · 2^{-k}` at the position `k`, with a finite
constant `C` for each tower. -/
theorem exists_baseValue_le (i : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, baseValue i k ≤ C * 2⁻¹ ^ k := by
  classical
  suffices h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k,
      (chargeAt i 0 k + if i = 0 then ∑' l', chargeAt (k + 1) 0 l' else 0) ≤ C * 2⁻¹ ^ k by
    obtain ⟨C, hC, hle⟩ := h
    refine ⟨C * 2, ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top, fun k => ?_⟩
    rw [← tsum_half_pow]
    exact ENNReal.tsum_le_tsum fun l => hle (k + l)
  cases i with
  | zero =>
    refine ⟨4, ENNReal.ofNat_ne_top, fun k => ?_⟩
    rw [if_pos rfl, tsum_chargeAt_program]
    have h1 : (2 + if ((program k).eval 0).Dom then 1 else 0 : ℝ≥0∞) ≤ 3 := by
      split_ifs
      · rw [show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
      · norm_num
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ 2⁻¹ ^ k :=
      pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr one_le_two) k.le_succ
    calc chargeAt 0 0 k + _ ≤ 2⁻¹ ^ k + 2⁻¹ ^ k * 3 :=
          add_le_add (chargeAt_le_pow 0 0 k (Or.inr rfl)) (mul_le_mul' h2 h1)
      _ = 4 * 2⁻¹ ^ k := by ring
  | succ n =>
    have hone : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two)
    simp only [Nat.succ_ne_zero, if_false, add_zero, chargeAt_program]
    by_cases h : ((program n).eval 0).Dom
    · obtain ⟨t, ht⟩ := (exists_halted_iff _ _).mpr h
      refine ⟨1 + 2 ^ t, by finiteness, fun k => ?_⟩
      refine (mul_le_of_le_one_left zero_le hone).trans ?_
      rw [add_mul, one_mul]
      refine add_le_add le_rfl ?_
      split_ifs with hk
      · have hkt : k ≤ t := EnumeratedFloorCodeWitness.le_of_firstHalt ht hk
        calc (1 : ℝ≥0∞) = 2 ^ k * 2⁻¹ ^ k := by
              rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
          _ ≤ 2 ^ t * 2⁻¹ ^ k :=
              mul_le_mul' (pow_le_pow_right₀ one_le_two hkt) le_rfl
      · exact zero_le
    · refine ⟨1, ENNReal.one_ne_top, fun k => ?_⟩
      rw [EnumeratedFloorCodeWitness.firstHalt_eq_false h, one_mul]
      simpa using mul_le_of_le_one_left (b := (2⁻¹ : ℝ≥0∞) ^ k) zero_le hone

/-- Every chain of the solution decreases geometrically. -/
theorem exists_solution_le (i j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, solution i j k ≤ C * 2⁻¹ ^ k := by
  induction j with
  | zero => exact exists_baseValue_le i
  | succ j ih =>
    obtain ⟨C, hC, hle⟩ := ih
    refine ⟨(1 + C) * 2, by finiteness, fun k => ?_⟩
    rw [← tsum_half_pow]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [add_mul, one_mul]
    exact add_le_add (chargeAt_le_pow _ _ _ (Or.inl j.succ_ne_zero)) (hle _)

/-- **The solution is a solved charge.** -/
theorem isSolvedCharge_solution :
    tower.IsSolvedCharge charge shares fun R => solution R.1 R.2.1 R.2.2 := by
  refine ⟨fun R => ?_, fun R => ?_, chargedPhiAtShares_solution⟩
  · rw [← congrFun chargedPhiAtShares_solution R]
    obtain ⟨i, j, k⟩ := R
    rw [chargedPhiAtShares_eq]
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr (isPositiveCharge_charge (i, j, k) ())) le_self_add
  · obtain ⟨C, hC, hle⟩ := exists_solution_le R.1 R.2.1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (by finiteness)) (hle R.2.2)

/-! ### The value that is not computable -/

/-- The sum of `2^{-(n+1)}` over the programs `n` that halt on input `0`. -/
def haltingSum : ℝ≥0∞ :=
  open Classical in ∑' n, 2⁻¹ ^ (n + 1) * if ((program n).eval 0).Dom then 1 else 0

/-- **The solved charge at the first rule** is `4` plus the sum of `2^{-(n+1)}` over the programs
`n` that halt on input `0`. -/
theorem chargedLfp_zero : tower.chargedLfp charge shares (0, 0, 0) = 4 + haltingSum := by
  classical
  rw [← eq_chargedLfp_of_isSolvedCharge isSolvedCharge_solution]
  change baseValue 0 0 = _
  simp only [baseValue, if_true, zero_add, chargeAt_zero_tower, tsum_chargeAt_program, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ← add_assoc]
  refine congrArg₂ _ ?_ ?_
  · have h : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2 = 2 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_inv_two_pow_add_one, one_mul]
    rw [h, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    norm_num
  · exact tsum_congr fun n => by congr

/-- The programs below `t` that have halted by step `t`, weighted. -/
def stageSum (t : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range t, 2⁻¹ ^ (n + 1) * if halted (program n) 0 t = true then 1 else 0

/-- The sum at every stage is at most the sum over the halting programs. -/
theorem stageSum_le (t : ℕ) : stageSum t ≤ haltingSum := by
  classical
  refine (Finset.sum_le_sum fun n _ => mul_le_mul' le_rfl ?_).trans (ENNReal.sum_le_tsum _)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ((exists_halted_iff _ _).mp ⟨t, h1⟩) h2
  · exact zero_le
  · exact le_rfl

/-- The stages reach the sum. -/
theorem haltingSum_le_iSup : haltingSum ≤ ⨆ t, stageSum t := by
  classical
  rw [haltingSum, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have h : ∀ n, ∃ t, ((program n).eval 0).Dom → halted (program n) 0 t = true := fun n => by
    by_cases hn : ((program n).eval 0).Dom
    · obtain ⟨t, ht⟩ := (exists_halted_iff _ _).mpr hn
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose τ hτ using h
  set t := N + ∑ n ∈ Finset.range N, τ n
  refine le_trans ?_ (le_iSup stageSum t)
  refine (Finset.sum_le_sum fun n hn => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right N _)))
  refine mul_le_mul' le_rfl ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (halted_mono ?_ (hτ n h1)) h2
    exact (Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) hn).trans
      (Nat.le_add_left _ _)
  · exact zero_le
  · exact le_rfl

/-- The sum over the halting programs is finite. -/
theorem haltingSum_ne_top : haltingSum ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun n => ?_).trans
    ENNReal.tsum_inv_two_pow_add_one.le)
  refine mul_le_of_le_one_right zero_le ?_
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- The fraction codes of the stages. -/
def stageCode (t : ℕ) : FracCode :=
  FracCode.sum ((List.range t).map fun n =>
    bif halted (program n) 0 t then FracCode.pow (some (1, 1)) (n + 1) else FracCode.ofNat 0)

/-- Whether program `n` has halted by step `t` is primitive recursive in `n` and `t`. -/
theorem primrec_halted_program : Primrec fun q : ℕ × ℕ => halted (program q.1) 0 q.2 :=
  ShareScaleAboveOneHaltingWitness.primrec_halted.comp
    (((Primrec.ofNat Code).comp Primrec.fst).pair Primrec.snd)

/-- The code of the sum at a stage is primitive recursive. -/
theorem primrec_stageCode : Primrec stageCode :=
  FracCode.primrec_sum.comp (Primrec.list_map Primrec.list_range
    (Primrec.cond (primrec_halted_program.comp (Primrec.snd.pair Primrec.fst))
      (FracCode.primrec₂_pow.comp (Primrec.const _) (Primrec.succ.comp Primrec.snd))
      (Primrec.const _)).to₂)

/-- The sum of the list of the values of `g` below `s` is the sum over the range. -/
theorem sum_map_range (g : ℕ → ℝ≥0∞) (s : ℕ) :
    ((List.range s).map g).sum = ∑ n ∈ Finset.range s, g n := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

/-- The code `stageCode t` names the sum at stage `t`. -/
theorem ofFracCode_stageCode (t : ℕ) : ENNReal.ofFracCode (stageCode t) = stageSum t := by
  rw [stageCode, ENNReal.ofFracCode_sum, List.map_map, stageSum, sum_map_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Function.comp_apply]
  cases halted (program n) 0 t
  · simp
  · simp only [cond_true, if_true, mul_one]
    exact ENNReal.ofFracCode_pow_half _

/-- **The sum over the halting programs is not upper semicomputable.** -/
theorem not_isUpperSemicomputable_haltingSum :
    ¬ ENNReal.IsUpperSemicomputable fun _ : Unit => haltingSum := by
  intro h
  -- at every stage, what is missing from the sum, measured against the program's own weight
  have h1 : ENNReal.IsUpperSemicomputable fun q : Code × ℕ => haltingSum - stageSum q.2 := by
    refine (h.comp (f := fun _ : Code × ℕ => ()) (Computable.const ())).sub ?_
      fun _ => Or.inl haltingSum_ne_top
    refine (congrArg ENNReal.IsLowerSemicomputable (funext fun q : Code × ℕ =>
      ofFracCode_stageCode q.2)).mp
      (ENNReal.isComputable_ofFracCode (primrec_stageCode.to_comp.comp Computable.snd)).1
  have h2 : ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
      ENNReal.ofFracCode (FracCode.pow (FracCode.ofNat 2) (Encodable.encode q.1 + 1)) *
        (haltingSum - stageSum q.2) +
          ENNReal.ofFracCode (bif halted q.1 0 q.2 then FracCode.ofNat 1 else FracCode.ofNat 0) :=
    (h1.ofFracCode_mul (FracCode.primrec₂_pow.comp (Primrec.const _)
      (Primrec.succ.comp (Primrec.encode.comp Primrec.fst))).to_comp fun q : Code × ℕ => by
        have h2 : ENNReal.ofFracCode (FracCode.pow (FracCode.ofNat 2) (Encodable.encode q.1 + 1)) ≠
            ⊤ := by rw [ENNReal.ofFracCode_pow]; simp
        exact fun h0 => h2 (by rw [h0]; rfl)).add
      (ENNReal.isComputable_ofFracCode (Primrec.cond
        ShareScaleAboveOneHaltingWitness.primrec_halted (Primrec.const _)
        (Primrec.const _)).to_comp).2
  refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
    (n := 0) (a := 0) (b := 1) one_pos (fun e he => ?_) (fun e he => ?_)
    (ENNReal.IsUpperSemicomputable.iInf (y := fun (e : Code) (t : ℕ) =>
      ENNReal.ofFracCode (FracCode.pow (FracCode.ofNat 2) (Encodable.encode e + 1)) *
        (haltingSum - stageSum t) +
          ENNReal.ofFracCode (bif halted e 0 t then FracCode.ofNat 1 else FracCode.ofNat 0)) h2)
  · refine le_iInf fun t => ?_
    cases ht : halted e 0 t
    · refine le_trans ?_ le_self_add
      have hprog : program (Encodable.encode e) = e := Denumerable.ofNat_encode e
      have hle : stageSum t + 2⁻¹ ^ (Encodable.encode e + 1) ≤ haltingSum := by
        classical
        have hs : stageSum t + 2⁻¹ ^ (Encodable.encode e + 1) ≤
            ∑ n ∈ Finset.range t ∪ {Encodable.encode e},
              (2⁻¹ : ℝ≥0∞) ^ (n + 1) * if ((program n).eval 0).Dom then 1 else 0 := by
          have hterm : ∀ n, (2⁻¹ : ℝ≥0∞) ^ (n + 1) *
              (if halted (program n) 0 t = true then 1 else 0) +
                (if n = Encodable.encode e then 2⁻¹ ^ (n + 1) else 0) ≤
              2⁻¹ ^ (n + 1) * if ((program n).eval 0).Dom then 1 else 0 := fun n => by
            by_cases hn : n = Encodable.encode e
            · subst hn
              simp [hprog, ht, he]
            · simp only [hn, if_false, add_zero]
              refine mul_le_mul' le_rfl ?_
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exact absurd ((exists_halted_iff _ _).mp ⟨t, h1⟩) h2
              · exact zero_le
              · exact le_rfl
          refine le_trans ?_ (Finset.sum_le_sum fun n _ => hterm n)
          rw [Finset.sum_add_distrib]
          refine add_le_add (Finset.sum_le_sum_of_subset Finset.subset_union_left) ?_
          rw [Finset.sum_ite_eq' _ (Encodable.encode e), if_pos (by simp)]
        exact hs.trans (ENNReal.sum_le_tsum _)
      have hst : stageSum t ≠ ⊤ := ne_top_of_le_ne_top haltingSum_ne_top (stageSum_le t)
      have hsub : (2⁻¹ : ℝ≥0∞) ^ (Encodable.encode e + 1) ≤ haltingSum - stageSum t :=
        ENNReal.le_sub_of_add_le_left hst hle
      rw [ENNReal.ofFracCode_pow, ENNReal.ofFracCode_ofNat]
      calc (1 : ℝ≥0∞) = 2 ^ (Encodable.encode e + 1) * 2⁻¹ ^ (Encodable.encode e + 1) := by
            rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ _ := mul_le_mul' (by norm_num) hsub
    · refine le_trans (le_of_eq ?_) le_add_self
      simp
  · have hh : ∀ t, halted e 0 t = false := fun t => by
      by_contra h
      exact he ((exists_halted_iff e 0).mp ⟨t, by simpa using h⟩)
    have hinf : ⨅ t, (haltingSum - stageSum t) = 0 := by
      rw [← ENNReal.sub_iSup haltingSum_ne_top]
      exact tsub_eq_zero_of_le haltingSum_le_iSup
    simp only [hh, cond_false, ENNReal.ofFracCode_ofNat, Nat.cast_zero, add_zero,
      ENNReal.ofFracCode_pow]
    rw [← ENNReal.mul_iInf_of_ne (by simp) (by finiteness), hinf, mul_zero]

/-- **The solved charge at the first rule is not computable.** -/
theorem not_isComputable_chargedLfp_zero :
    ¬ ENNReal.IsComputable fun _ : Unit => tower.chargedLfp charge shares (0, 0, 0) := by
  intro h
  refine not_isUpperSemicomputable_haltingSum ?_
  have h1 := h.2.sub (ENNReal.isComputable_ofFracCode
    (Computable.const (FracCode.ofNat 4) : Computable fun _ : Unit => FracCode.ofNat 4)).1
    fun _ => Or.inr (by simp)
  refine (congrArg ENNReal.IsUpperSemicomputable (funext fun _ => ?_)).mp h1
  rw [chargedLfp_zero, ENNReal.ofFracCode_ofNat]
  exact ENNReal.add_sub_cancel_left ENNReal.ofNat_ne_top

/-! ### The presentation -/

/-- The shares are a computable row. -/
theorem isComputableRow_shares : presentation.IsComputableRow fun _ => shares :=
  ⟨fun _ _ => FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ => by simp [shares]⟩

/-- The fraction codes of the charge. -/
def chargeCode (R : ℕ × ℕ × ℕ) : FracCode :=
  FracCode.add (FracCode.pow (some (1, 1)) (R.1 + R.2.2))
    (bif decide (R.2.1 = 0) && decide (R.1 ≠ 0) && firstHalt (program (R.1 - 1)) R.2.2 then
      FracCode.pow (some (1, 1)) R.1 else FracCode.ofNat 0)

/-- The code of the charge is computable. -/
theorem computable_chargeCode : Computable chargeCode := by
  have hi : Primrec fun R : ℕ × ℕ × ℕ => R.1 := Primrec.fst
  have hj : Primrec fun R : ℕ × ℕ × ℕ => R.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun R : ℕ × ℕ × ℕ => R.2.2 := Primrec.snd.comp Primrec.snd
  have hh : Computable fun R : ℕ × ℕ × ℕ => firstHalt (program (R.1 - 1)) R.2.2 :=
    computable₂_firstHalt.comp ((Primrec.ofNat Code).comp
      (Primrec.nat_sub.comp hi (Primrec.const 1))).to_comp hk.to_comp
  have h1 : Primrec fun R : ℕ × ℕ × ℕ => decide (R.2.1 = 0) :=
    Primrec.eq.decide.comp hj (Primrec.const 0)
  have h2 : Primrec fun R : ℕ × ℕ × ℕ => decide (R.1 ≠ 0) :=
    (Primrec.not.comp (Primrec.eq.decide.comp hi (Primrec.const 0))).of_eq fun R => by simp
  exact FracCode.primrec₂_add.to_comp.comp
    (FracCode.primrec₂_pow.comp (Primrec.const _) (Primrec.nat_add.comp hi hk)).to_comp
    (Computable.cond (Primrec.and.to_comp.comp (Primrec.and.comp h1 h2).to_comp hh)
      (FracCode.primrec₂_pow.comp (Primrec.const _) hi).to_comp (Computable.const _))

/-- The charge is a computable row. -/
theorem isComputableRow_charge :
    presentation.IsComputableRow fun _ R p => (charge R p : ℝ≥0∞) := by
  refine ⟨fun _ q => chargeCode q.1, (computable_chargeCode.comp
    (Computable.fst.comp Computable.snd)).to₂, fun _ R _ => ?_⟩
  obtain ⟨i, j, k⟩ := R
  change chargeAt i j k = ENNReal.ofFracCode (chargeCode (i, j, k))
  rw [chargeAt_eq, chargeCode, ENNReal.ofFracCode_add, ENNReal.ofFracCode_pow_half]
  refine congrArg _ ?_
  dsimp only
  cases (decide (j = 0) && decide (i ≠ 0) && firstHalt (program (i - 1)) k)
  · simp
  · rw [cond_true, ENNReal.ofFracCode_pow_half, if_pos rfl]

/-- **No rule is productive**: every production references the next rule of its chain. -/
theorem not_isProductive (R : ℕ × ℕ × ℕ) : ¬ tower.IsProductive R := by
  intro h
  induction h with
  | @step R p _ ih =>
    refine ih (R.1, R.2.1, R.2.2 + 1) ?_
    simp [refs]

/-- **Under the positive rule floor alone a solved charge can be the only one and not computable.**
On the tower of chains, one production per rule at share one, presented by computable reference
lists with the charge a computable row: the charge is positive, the positive rule floor holds, no
rule is productive; the least fixed point is a solved charge and the only one; its value at the
rule `(0, 0, 0)` is not computable; and at every indexing of the rules with finitely many rules at
each level, the least fixed point of every rule truncation that holds the later rules at `∞` is `∞`
at every rule, so the rule-truncation limit is not the solved charge. -/
theorem unique_solvedCharge_not_isComputable :
    presentation.IsComputableRow (fun _ R p => (charge R p : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun _ => shares) ∧
      tower.IsPositiveCharge charge ∧ tower.HasPositiveRuleFloor charge shares ∧
      tower.IsShareProfile shares ∧ (∀ R, ¬ tower.IsProductive R) ∧
      tower.IsSolvedCharge charge shares (tower.chargedLfp charge shares) ∧
      (∀ y, tower.IsSolvedCharge charge shares y → y = tower.chargedLfp charge shares) ∧
      (¬ ENNReal.IsComputable fun _ : Unit => tower.chargedLfp charge shares (0, 0, 0)) ∧
      ∀ e : ℕ × ℕ × ℕ → ℕ, (∀ N, {R | e R ≤ N}.Finite) → ∀ N R,
        OrderHom.lfp (tower.layerPhiAtShares charge shares {R | N < e R} fun _ => ⊤) R = ⊤ := by
  refine ⟨isComputableRow_charge, isComputableRow_shares, isPositiveCharge_charge,
    hasPositiveRuleFloor, isShareProfile_shares, not_isProductive, ?_,
    fun y hy => eq_chargedLfp_of_isSolvedCharge hy, not_isComputable_chargedLfp_zero,
    fun e he N R => ?_⟩
  · rw [← eq_chargedLfp_of_isSolvedCharge isSolvedCharge_solution]
    exact isSolvedCharge_solution
  · refine lfp_layerPhiAtShares_top_eq_top_of_not_isProductive hasPositiveRuleFloor
      isShareProfile_shares.1 (fun R _ => (isShareProfile_shares.2 R).le) ?_ (not_isProductive R)
    refine (he N).subset fun S hS => ?_
    exact not_lt.mp (show ¬ N < e S from hS)

end ChainTowerWitness

end CountableSkeleton

end PricedGrammars

end

end
