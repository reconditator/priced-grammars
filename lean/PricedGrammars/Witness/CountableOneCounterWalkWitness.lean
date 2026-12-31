/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Witness.CountableBoundaryWalkWitness
public import PricedGrammars.Witness.CountableKilledLinearWalkWitness
import PricedGrammars.Countable.SkeletonRuleIsoPricing
import PricedGrammars.Witness.CountableBoundaryWalkRootWitness
import PricedGrammars.Witness.CountableKilledLinearWalkTailWitness

/-!
# The boundary walk and the killed linear walk as one-counter patterns

Two witness grammars on the rules `ℕ` are one-counter patterns with one rule per level and boundary
`n_∂ = 1`, by an isomorphism of countable skeletons onto an instance of
`CountableSkeleton.oneCounter`:

* the boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩`
  (`CountableSkeleton.BoundaryWalkWitness.boundaryWalk`), interior shifts `−1, +1, +2`;
* the killed linear walk `R_1 → ⟨R_2⟩ | a`, `R_i → ⟨R_{i+1}⟩ | ⟨R_{i−1}⟩`
  (`CountableSkeleton.KilledLinearWalkWitness.killedWalk`, level `i` for `R_{i+1}`), interior
  shifts `+1, −1`.

Through the transfer lemmas of `CountableSkeleton.SkeletonRuleIso` the proved facts of the two
witnesses are read on the patterns: for the boundary walk at equal shares and the unit charge, the
expected charge, the bound `(1 + √2)^n ≤ Γ̄_n`, the finishing probabilities `(1 + √2)^{−(n+1)}` of
the root-choice law and its conditioned interior rows; the share series of the pattern is
`shr(𝔷) = (1/𝔷 + 1/𝔷² + 𝔷)/3`, with greatest nonzero root `1 + √2`. For the killed linear walk
under the rows `(pw, 1 − pw)`: finishing at `0 < pw ≤ 1/2`, and the depth tail at `pw = 1/2`.

## Main definitions

* `OneCounterPattern.OneCounterWalkWitness.boundaryWalkPattern`,
  `OneCounterPattern.OneCounterWalkWitness.boundaryWalkIso` — the boundary walk as a pattern.
* `OneCounterPattern.OneCounterWalkWitness.killedWalkPattern`,
  `OneCounterPattern.OneCounterWalkWitness.killedWalkIso` — the killed linear walk as a pattern.
* `OneCounterPattern.OneCounterWalkWitness.thirdPattern`,
  `OneCounterPattern.OneCounterWalkWitness.rowPattern` — the equal shares and the rows
  `(pw, 1 − pw)` on the patterns.

## Main results

* `OneCounterPattern.OneCounterWalkWitness.boundaryWalkPattern_facts` — on the boundary-walk
  pattern at equal shares and the unit charge: a share profile, share-homogeneous with the unit
  charge; `Γ̄(n) = Γ̄` of the boundary walk at `R_n`; `(1 + √2)^n ≤ Γ̄(n)`; the finishing
  probabilities `(1 + √2)^{−(n+1)}`; the conditioned interior rows `(1 + √2)^{−j}/3`.
* `OneCounterPattern.OneCounterWalkWitness.exists_chart_ne_thirdPattern` — the priced rows of the
  pattern at equal shares and the unit charge depend on the level.
* `OneCounterPattern.OneCounterWalkWitness.shareHarmonic_thirdPattern` — at `𝔷 ≠ 0`,
  `shr(𝔷) = (1/𝔷 + 1/𝔷² + 𝔷)/3`.
* `OneCounterPattern.OneCounterWalkWitness.isGreatest_shareHarmonic_thirdPattern` — `1 + √2` is
  the greatest nonzero root of `shr(𝔷) = 1`.
* `OneCounterPattern.OneCounterWalkWitness.killedWalkPattern_facts` — the rows `(pw, 1 − pw)` on
  the killed-walk pattern are level-homogeneous, finish at `0 < pw ≤ 1/2`, and at `pw = 1/2` leave
  mass `binom(n, ⌊n/2⌋)/2^n` on the derivations from level `0` of height above `n`.

* `OneCounterPattern.OneCounterWalkWitness.localRate_rowPattern`,
  `OneCounterPattern.OneCounterWalkWitness.isRTransient_rowPattern_half` — the local rate
  `2·√(pw(1 − pw))` at `0 < pw < 1`, and R-transience at `pw = 1/2`, at every level.

## Modeling decisions

* **Boundary lists at every level.** The boundary list of the pattern is the base row read at
  every level (`Fin 3`, `Fin 2`), used only at level `0`; its reference multiset is the base
  reference multiset moved to the rules `ℕ × Unit`.
* **The rule bijection** is `n ↦ (n, ())`; the production bijection is the boundary list at
  level `0` and the interior list above.

## Scope

* The expected size and the asymptotic statements of the killed walk are not restated on the
  pattern (`CountableSkeleton.SkeletonRuleIso.expectedSize_ruleEquiv` carries the first); the
  read-off and exactness of the boundary walk are not carried.
* Witnesses only; the general transfer is in `CountableSkeleton.SkeletonRuleIso`.

## Tags

witness, one-counter pattern, boundary walk, killed walk, isomorphism, share series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

universe u v

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

namespace OneCounterWalkWitness

/-- The interior shifts of the boundary walk: production `0` steps down, `1` and `2` up. -/
def walkShift : Fin 3 → ℤ := ![-1, 1, 2]

/-- **The boundary walk as a one-counter pattern**: boundary `1`, one rule per level; the boundary
list is the base row, the interior production `p` references the level `n + walkShift p` once. -/
abbrev boundaryWalkPattern : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Fin 3
  InteriorProduction _ := Fin 3
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult n _ p := (BoundaryWalkWitness.boundaryWalk.mult n p).mapDomain fun m => (m, ())
  interiorMult _ p := Finsupp.single (walkShift p, ()) 1
  neg_nBd_le_shift _ p y hy := by
    rw [Finsupp.single_apply_ne_zero] at hy
    rw [hy.1]
    fin_cases p <;> simp [walkShift]

/-- The productions of the boundary walk at `R_n` as those of the pattern at level `n`. -/
def boundaryWalkProd : ∀ n, Fin 3 ≃ (oneCounter boundaryWalkPattern).Production (n, ())
  | 0 => boundaryWalkPattern.boundaryEquiv (n := 0) Nat.zero_lt_one ()
  | k + 1 => boundaryWalkPattern.interiorEquiv (n := k + 1) (by simp) ()

theorem mapDomain_pairUnit_apply (f : ℕ →₀ ℕ) (S : ℕ) :
    (f.mapDomain fun m => (m, ())) (S, ()) = f S :=
  Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).1) f S

/-- **The boundary walk is a one-counter pattern**: an isomorphism of countable skeletons onto
`oneCounter boundaryWalkPattern`, rules `n ↦ (n, ())`. -/
def boundaryWalkIso :
    SkeletonRuleIso BoundaryWalkWitness.boundaryWalk (oneCounter boundaryWalkPattern) :=
  SkeletonRuleIso.ofMultEq (Equiv.prodPUnit ℕ).symm boundaryWalkProd fun n p S => by
    rcases n with _ | k
    · exact mapDomain_pairUnit_apply _ S
    · change Finsupp.single (walkShift p, ()) 1 ((S : ℤ) - (k + 1 : ℕ), ()) = _
      simp only [BoundaryWalkWitness.dest, Finsupp.single_apply, Prod.mk.injEq, and_true,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, if_false]
      fin_cases p <;> simp [walkShift] <;> split_ifs <;> omega

@[simp]
theorem boundaryWalkIso_ruleEquiv (n : ℕ) : boundaryWalkIso.ruleEquiv n = (n, ()) := rfl

/-- The equal shares `1/3` on the boundary-walk pattern. -/
def thirdPattern : ∀ R, (oneCounter boundaryWalkPattern).Production R → ℝ≥0∞ := fun _ _ => 3⁻¹

/-- **The share series of the boundary-walk pattern** at equal shares is
`shr(𝔷) = (1/𝔷 + 1/𝔷² + 𝔷)/3`, at every `𝔷 ≠ 0`. -/
theorem shareHarmonic_thirdPattern {z : ℝ} (hz : z ≠ 0) :
    boundaryWalkPattern.shareHarmonic thirdPattern () z = (1 / z + 1 / z ^ 2 + z) / 3 := by
  simp only [shareHarmonic, shiftPolynomial, interiorRow, thirdPattern, Fin.sum_univ_three,
    walkShift]
  simp [ENNReal.toReal_inv]
  field_simp
  ring

/-- **The greatest nonzero root of `shr(𝔷) = 1` is `1 + √2`**, for the share series `shr` of the
boundary-walk pattern at equal shares. -/
theorem isGreatest_shareHarmonic_thirdPattern :
    IsGreatest {z : ℝ | z ≠ 0 ∧ boundaryWalkPattern.shareHarmonic thirdPattern () z = 1}
      (1 + Real.sqrt 2) := by
  have hset : {z : ℝ | z ≠ 0 ∧ boundaryWalkPattern.shareHarmonic thirdPattern () z = 1} =
      {z : ℝ | z ≠ 0 ∧ (1 / z + 1 / z ^ 2 + z) / 3 = 1} := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (shareHarmonic_thirdPattern hz).symm.trans h⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, (shareHarmonic_thirdPattern hz).trans h⟩
  rw [hset]
  exact BoundaryWalkRootWitness.isGreatest_root

/-- **The boundary walk read on its pattern** (equal shares, unit charge): `thirdPattern` is a
share profile, share-homogeneous with the unit charge; the least fixed point of the charged operator
at `(n, ())` is the boundary walk's at `R_n`, at least `(1 + √2)^n`; the finishing probabilities of
the rows `1/3` are `(1 + √2)^{−(n+1)}`; and their conditioned interior rows are `(1 + √2)^{−j}/3` at
the shifts `j = −1, +1, +2`. -/
theorem boundaryWalkPattern_facts :
    (oneCounter boundaryWalkPattern).IsShareProfile thirdPattern ∧
    boundaryWalkPattern.IsShareHomogeneous (oneCounter boundaryWalkPattern).unitCharge
      thirdPattern ∧
    (∀ n, (oneCounter boundaryWalkPattern).chargedLfp
        (oneCounter boundaryWalkPattern).unitCharge thirdPattern (n, ()) =
      BoundaryWalkWitness.boundaryWalk.chargedLfp
        BoundaryWalkWitness.boundaryWalk.unitCharge BoundaryWalkWitness.third n) ∧
    (∀ n, ENNReal.ofReal ((1 + Real.sqrt 2) ^ n) ≤
      (oneCounter boundaryWalkPattern).chargedLfp
        (oneCounter boundaryWalkPattern).unitCharge thirdPattern (n, ())) ∧
    (∀ n, (oneCounter boundaryWalkPattern).extinctionVector thirdPattern (n, ()) =
      BoundaryWalkWitness.growth⁻¹ ^ (n + 1)) ∧
    ∀ k, (oneCounter boundaryWalkPattern).extinctionDualRows thirdPattern (k + 1, ())
        (boundaryWalkPattern.interiorProd (n := k + 1) (by simp) 0) =
          3⁻¹ * BoundaryWalkWitness.growth ∧
      (oneCounter boundaryWalkPattern).extinctionDualRows thirdPattern (k + 1, ())
        (boundaryWalkPattern.interiorProd (n := k + 1) (by simp) 1) =
          3⁻¹ * BoundaryWalkWitness.growth⁻¹ ∧
      (oneCounter boundaryWalkPattern).extinctionDualRows thirdPattern (k + 1, ())
        (boundaryWalkPattern.interiorProd (n := k + 1) (by simp) 2) =
          3⁻¹ * BoundaryWalkWitness.growth⁻¹ ^ 2 := by
  have hm : ∀ n p, thirdPattern (boundaryWalkIso.ruleEquiv n)
      (boundaryWalkIso.productionEquiv n p) = BoundaryWalkWitness.third n p := fun _ _ => rfl
  have hγ : ∀ n p, (oneCounter boundaryWalkPattern).unitCharge (boundaryWalkIso.ruleEquiv n)
      (boundaryWalkIso.productionEquiv n p) = BoundaryWalkWitness.boundaryWalk.unitCharge n p :=
    fun _ _ => rfl
  have hΓ := boundaryWalkIso.chargedLfp_ruleEquiv hγ hm
  have hq := boundaryWalkIso.extinctionVector_ruleEquiv hm
  have hd := boundaryWalkIso.extinctionDualRows_ruleEquiv hm
  refine ⟨(boundaryWalkIso.isShareProfile_iff hm).mpr BoundaryWalkWitness.isShareProfile_third,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hΓ,
    fun n => (BoundaryWalkWitness.growth_pow_le_chargedLfp n).trans_eq (hΓ n).symm,
    fun n => (hq n).trans (congrFun BoundaryWalkWitness.extinctionVector_third n), fun k => ?_⟩
  obtain ⟨h0, h1, h2⟩ := BoundaryWalkWitness.extinctionDualRows_third_succ k
  exact ⟨(hd (k + 1) 0).trans h0, (hd (k + 1) 1).trans h1, (hd (k + 1) 2).trans h2⟩

/-- **The priced rows of the boundary-walk pattern depend on the level** (equal shares, unit
charge): some interior production is priced differently at some level `n ≥ 1` than at level `1`,
although the shares and the charge are the same at every interior level. -/
theorem exists_chart_ne_thirdPattern :
    ∃ (n : ℕ) (p : Fin 3), 1 ≤ n ∧
      (oneCounter boundaryWalkPattern).chart (oneCounter boundaryWalkPattern).unitCharge
          thirdPattern (n, ()) (boundaryWalkProd n p) ≠
        (oneCounter boundaryWalkPattern).chart (oneCounter boundaryWalkPattern).unitCharge
          thirdPattern (1, ()) (boundaryWalkProd 1 p) := by
  have hm : ∀ n p, thirdPattern (boundaryWalkIso.ruleEquiv n)
      (boundaryWalkIso.productionEquiv n p) = BoundaryWalkWitness.third n p := fun _ _ => rfl
  have hγ : ∀ n p, (oneCounter boundaryWalkPattern).unitCharge (boundaryWalkIso.ruleEquiv n)
      (boundaryWalkIso.productionEquiv n p) = BoundaryWalkWitness.boundaryWalk.unitCharge n p :=
    fun _ _ => rfl
  obtain ⟨n, q, hn, hne⟩ := BoundaryWalkWitness.exists_chart_ne_chart_one
  refine ⟨n, q, hn, ?_⟩
  rw [← boundaryWalkIso.chart_ruleEquiv hγ hm n q, ← boundaryWalkIso.chart_ruleEquiv hγ hm 1 q]
    at hne
  exact hne

/-- The interior shifts of the killed linear walk: production `0` steps up, `1` down. -/
def killedShift : Fin 2 → ℤ := ![1, -1]

/-- **The killed linear walk as a one-counter pattern**: boundary `1`, one rule per level; the
boundary list is the base row at level `0` (up, stop), the interior production `p` references the
level `n + killedShift p` once. -/
abbrev killedWalkPattern : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Fin 2
  InteriorProduction _ := Fin 2
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult n _ p := (KilledLinearWalkWitness.mult n p).mapDomain fun m => (m, ())
  interiorMult _ p := Finsupp.single (killedShift p, ()) 1
  neg_nBd_le_shift _ p y hy := by
    rw [Finsupp.single_apply_ne_zero] at hy
    rw [hy.1]
    fin_cases p <;> simp [killedShift]

/-- The productions of the killed linear walk at level `n` as those of the pattern. -/
def killedWalkProd : ∀ n, Fin 2 ≃ (oneCounter killedWalkPattern).Production (n, ())
  | 0 => killedWalkPattern.boundaryEquiv (n := 0) Nat.zero_lt_one ()
  | k + 1 => killedWalkPattern.interiorEquiv (n := k + 1) (by simp) ()

/-- **The killed linear walk is a one-counter pattern**: an isomorphism of countable skeletons onto
`oneCounter killedWalkPattern`, rules `n ↦ (n, ())`. -/
def killedWalkIso :
    SkeletonRuleIso KilledLinearWalkWitness.killedWalk (oneCounter killedWalkPattern) :=
  SkeletonRuleIso.ofMultEq (Equiv.prodPUnit ℕ).symm killedWalkProd fun n p S => by
    rcases n with _ | k
    · exact mapDomain_pairUnit_apply _ S
    · change Finsupp.single (killedShift p, ()) 1 ((S : ℤ) - (k + 1 : ℕ), ()) = _
      simp only [KilledLinearWalkWitness.mult,
        Finsupp.single_apply, Prod.mk.injEq, and_true, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, if_false]
      fin_cases p <;> simp [killedShift, Finsupp.single_apply] <;> split_ifs <;> omega

@[simp]
theorem killedWalkIso_ruleEquiv (n : ℕ) : killedWalkIso.ruleEquiv n = (n, ()) := rfl

/-- The rows `(pw, 1 − pw)` (up, then down or stop) on the killed-walk pattern. Here `1 − pw` is
read as `0` at `pw > 1`. -/
def rowPattern (pw : ℝ≥0) : ∀ R, (oneCounter killedWalkPattern).Production R → ℝ≥0∞ :=
  fun _ s => Sum.elim (fun p => (KilledLinearWalkWitness.row pw p : ℝ≥0∞))
    (fun p => (KilledLinearWalkWitness.row pw p : ℝ≥0∞)) s.1

/-- **The killed linear walk read on its pattern**: the rows `(pw, 1 − pw)` are level-homogeneous;
at `0 < pw ≤ 1/2` they finish from every level; at `pw = 1/2` the mass of the derivations from
level `0` of height above `n` is `binom(n, ⌊n/2⌋)/2^n`. -/
theorem killedWalkPattern_facts :
    (∀ pw, killedWalkPattern.IsLevelHomogeneous (rowPattern pw)) ∧
    (∀ {pw : ℝ≥0} (_ : pw ≤ 1), 0 < pw → pw ≤ 1 / 2 →
      (oneCounter killedWalkPattern).IsFinishing (rowPattern pw)) ∧
    ∀ n : ℕ, (1 - (oneCounter killedWalkPattern).heightMass (rowPattern (1 / 2)) n (0, ())).toReal =
      (n.choose (n / 2) : ℝ) / 2 ^ n := by
  have hQ : ∀ (pw : ℝ≥0) (hpw : pw ≤ 1) n p, rowPattern pw (killedWalkIso.ruleEquiv n)
      (killedWalkIso.productionEquiv n p) = (KilledLinearWalkWitness.law pw hpw).rows n p := by
    intro pw hpw n p
    rcases n with _ | k <;> rfl
  refine ⟨fun _ _ _ _ _ => rfl, fun {pw} hpw h0 h1 => ?_, fun n => ?_⟩
  · funext R
    obtain ⟨n, ⟨⟩⟩ := R
    have := killedWalkIso.extinctionVector_ruleEquiv (hQ pw hpw) n
    rw [killedWalkIso_ruleEquiv] at this
    rw [this, KilledLinearWalkWitness.isFinishing_law hpw h0 h1]
    rfl
  · have := killedWalkIso.heightMass_ruleEquiv (hQ (1 / 2) KilledLinearWalkWitness.half_le_one)
      n 0
    rw [killedWalkIso_ruleEquiv] at this
    rw [this]
    exact KilledLinearWalkWitness.one_sub_heightMass_half_eq_choose n

/-- **The local rate of the killed-walk pattern**: at `0 < pw < 1` the rows `(pw, 1 − pw)` have
local rate `2·√(pw(1 − pw))` at every level. -/
theorem localRate_rowPattern {pw : ℝ≥0} (hpw : pw ≤ 1) (h0 : 0 < pw) (h1 : pw < 1) (n : ℕ) :
    (oneCounter killedWalkPattern).localRate (rowPattern pw) (n, ()) =
      KilledLinearWalkWitness.localRateValue pw := by
  have hQ : ∀ m p, rowPattern pw (killedWalkIso.ruleEquiv m) (killedWalkIso.productionEquiv m p) =
      (KilledLinearWalkWitness.law pw hpw).rows m p := by
    intro m p
    rcases m with _ | k <;> rfl
  rw [← killedWalkIso_ruleEquiv, killedWalkIso.localRate_ruleEquiv hQ]
  exact KilledLinearWalkWitness.localRate_law hpw h0 h1 n

/-- **R-transience of the killed-walk pattern at `pw = 1/2`**: the mean matrix of the rows
`(1/2, 1/2)` is R-transient at every level. -/
theorem isRTransient_rowPattern_half (n : ℕ) :
    ((oneCounter killedWalkPattern).meanMatrix (rowPattern (1 / 2))).IsRTransient (n, ()) := by
  have hQ : ∀ m p, rowPattern (1 / 2) (killedWalkIso.ruleEquiv m)
      (killedWalkIso.productionEquiv m p) =
        (KilledLinearWalkWitness.law (1 / 2) KilledLinearWalkWitness.half_le_one).rows m p := by
    intro m p
    rcases m with _ | k <;> rfl
  rw [← killedWalkIso_ruleEquiv, killedWalkIso.isRTransient_meanMatrix_ruleEquiv_iff hQ]
  exact KilledLinearWalkWitness.isRTransient_half n

end OneCounterWalkWitness

end OneCounterPattern

end PricedGrammars

end
