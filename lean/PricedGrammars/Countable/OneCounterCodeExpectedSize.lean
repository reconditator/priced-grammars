/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.OneCounterLinearCode
import Mathlib.Data.List.GetD
import PricedGrammars.Classical.Analysis.AntitoneTsumDecay
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.PrimrecBoundedQuantifier
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.OneCounterCodePositiveFinishing
import PricedGrammars.Countable.OneCounterComputableExpectedCharge
import PricedGrammars.Countable.OneCounterLinearDecidable
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# One algorithm for the expected size of the linear one-counter laws

On codes of linear one-counter patterns with rational laws and `m` rules per level, the expected
size is computed from the code. At a code of finite expected size a bound of the expected size on
the levels up to `n_∂` is found by search: once `(n_∂ + 1 + kU)·Σ_R (M^k 𝟙)(R) ≤ 1/2`, the sum over
the rules `R` of those levels and `U` a bound of the rise of the level, the expected sizes there sum
to at most twice the partial sums `Σ_{i<k} M^i 𝟙`. The bound spreads linearly to every level, and
the tails of the expected size are then bounded by computable fractions.

## Main definitions

* `LinearOneCounterCode.lowRules` — the rules of the levels up to `n_∂`, as a list.
* `LinearOneCounterCode.rise` — a bound of the rise of the level along a reference, read off the
  code.
* `LinearOneCounterCode.presentation` — the computable presentation of the skeletons of the codes,
  the code being the parameter.

## Main results

* `LinearOneCounterCode.sum_expectedSize_lowRules_le` — the bound at the levels up to `n_∂` from
  one power of the mean matrix.
* `LinearOneCounterCode.isComputable_expectedSize_ite` — the family that is the expected size at a
  code of finite expected size, and `∞` at every other code, is computable in the code and the rule.

## Modeling decisions

* The family is total on the codes: the codes of finite expected size are a computable predicate
  (`LinearOneCounterCode.computablePred_hasFiniteExpectedSize`), and the value at any other code is
  set to `∞`.

## Scope

* At a code whose expected size is infinite at some rule, the value of the family is `∞` at every
  rule, also where the expected size from that rule is finite.
* No bound on the running time is stated.

## Tags

one-counter pattern, probabilistic one-counter automaton, expected size, computable real
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

open CountableSkeleton

namespace LinearOneCounterCode

variable {m : ℕ} (c : LinearOneCounterCode m)

/-- The rules of the levels up to `n_∂`, as a list. -/
def lowRules : List (ℕ × Fin m) :=
  (List.range (c.nBd + 1)).flatMap fun n => (List.finRange m).map fun φ => (n, φ)

theorem mem_lowRules {R : ℕ × Fin m} : R ∈ c.lowRules ↔ R.1 ≤ c.nBd := by
  obtain ⟨n, φ⟩ := R
  simp [lowRules]

/-- The sum of the levels of the references of the rules of the levels up to `n_∂`: a bound of the
rise of the level along a reference. -/
def rise : ℕ :=
  (c.lowRules.map fun R => ((c.entries R).map fun e => e.2.elim 0 Prod.fst).sum).sum

/-- A reference of a rule of a level up to `n_∂` has level at most the rise. -/
theorem level_le_rise {R : ℕ × Fin m} (hR : R.1 ≤ c.nBd) {e : ℕ × Option (ℕ × Fin m)}
    (he : e ∈ c.entries R) {S : ℕ × Fin m} (hS : e.2 = some S) : S.1 ≤ c.rise := by
  have h1 : S.1 ≤ ((c.entries R).map fun e => e.2.elim 0 Prod.fst).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨e, he, by rw [hS]; rfl⟩)
  exact h1.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨R, c.mem_lowRules.2 hR, rfl⟩))

/-- **A reference rises by at most the rise of the code.** -/
theorem level_le_add_rise {R : ℕ × Fin m} {e : ℕ × Option (ℕ × Fin m)} (he : e ∈ c.entries R)
    {S : ℕ × Fin m} (hS : e.2 = some S) : S.1 ≤ R.1 + c.rise := by
  obtain ⟨n, φ⟩ := R
  rcases le_total n c.nBd with hn | hn
  · exact (c.level_le_rise hn he hS).trans (Nat.le_add_left _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [c.entries_add le_rfl] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨S', hS', rfl⟩ := Option.map_eq_some_iff.1 hS
    have := c.level_le_rise (R := (c.nBd, φ)) le_rfl he' hS'
    simp only
    omega

/-- A nonzero entry of the mean matrix of a coded law raises the level by at most the rise. -/
theorem level_le_of_meanMatrix_ne_zero {S T : ℕ × Fin m}
    (h : (oneCounter c.pattern).meanMatrix c.law.rows S T ≠ 0) : T.1 ≤ S.1 + c.rise := by
  obtain ⟨p, -, hp⟩ := ((oneCounter c.pattern).meanMatrix_ne_zero_iff _ S T).1 h
  obtain ⟨g, t, -, -, hg⟩ := c.exists_productionEquiv S
  rw [(hg p).1] at hp
  rcases he : ((c.entries S).get (g p)).2 with _ | S'
  · rw [he] at hp
    exact absurd rfl hp
  · rw [he, Option.elim_some, Finsupp.single_apply_ne_zero] at hp
    exact c.level_le_add_rise (List.get_mem _ _) (by rw [he, hp.1])

/-- The mean number of references of a coded law is at most one at every rule. -/
theorem meanMatrix_smul_one_le :
    (oneCounter c.pattern).meanMatrix c.law.rows • (1 : ℕ × Fin m → ℝ≥0∞) ≤ 1 :=
  meanMatrix_smul_one_le_of_refsBoundedBy_one c.refsBoundedBy_one c.law

/-- **A bound of the expected size at the levels up to `n_∂` from one power of the mean matrix**: at
a code of finite expected size, if `(n_∂ + 1 + kU)·Σ_R (M^k 𝟙)(R) ≤ 1/2`, the sum over the rules of
the levels up to `n_∂` and `U` the rise, the expected sizes at those rules sum to at most twice the
sum of the `k`-th partial sums. -/
theorem sum_expectedSize_lowRules_le
    (hfin : (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) {k : ℕ}
    (hk : ((c.nBd + 1 + k * c.rise : ℕ) : ℝ≥0∞) * (c.lowRules.map fun R =>
      ((oneCounter c.pattern).meanMatrix c.law.rows ^ k • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum ≤ 2⁻¹) :
    (c.lowRules.map ((oneCounter c.pattern).expectedSize c.law.rows)).sum ≤
      2 * (c.lowRules.map fun R => ∑ i ∈ Finset.range k,
        ((oneCounter c.pattern).meanMatrix c.law.rows ^ i • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum := by
  set M := (oneCounter c.pattern).meanMatrix c.law.rows with hM
  set y := (oneCounter c.pattern).expectedSize c.law.rows with hy
  set D := (c.lowRules.map y).sum with hD
  have hDtop : D ≠ ⊤ := by
    rw [hD]
    generalize c.lowRules = L
    induction L with
    | nil => simp
    | cons R L ih => simpa using ⟨hfin R, ih⟩
  have hle : ∀ R : ℕ × Fin m, R.1 ≤ c.pattern.nBd → y R ≤ D := fun R hR =>
    List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.2 ⟨R, c.mem_lowRules.2 hR, rfl⟩)
  have hlin := OneCounterPattern.expectedSize_le_mul_level_of_le c.isLawHomogeneous_law
    c.meanMatrix_smul_one_le hle
  have hstep : ∀ R ∈ c.lowRules, y R ≤ (∑ i ∈ Finset.range k, (M ^ i • (1 : ℕ × Fin m → ℝ≥0∞)) R) +
      D * ((c.nBd + 1 + k * c.rise : ℕ) : ℝ≥0∞) * (M ^ k • (1 : ℕ × Fin m → ℝ≥0∞)) R := by
    intro R hR
    have h1 := congrFun (NonnegKernel.sum_range_add_pow_smul_eq M
      (y := y) (NonnegKernel.potential_eq M 1) k) R
    rw [← h1, Pi.add_apply, Finset.sum_apply]
    gcongr
    calc (M ^ k • y) R ≤ (M ^ k • fun T : ℕ × Fin m => D * ((T.1 + 1 : ℕ) : ℝ≥0∞)) R :=
          NonnegKernel.smul_mono_right _ hlin R
      _ = D * (M ^ k • fun T : ℕ × Fin m => ((T.1 + 1 : ℕ) : ℝ≥0∞)) R :=
          NonnegKernel.pow_smul_const_mul_apply _ k _ _ R
      _ ≤ D * (((R.1 + 1 + k * c.rise : ℕ) : ℝ≥0∞) * (M ^ k • (1 : ℕ × Fin m → ℝ≥0∞)) R) := by
          gcongr
          exact OneCounterPattern.pow_smul_level_le
            (fun S T => c.level_le_of_meanMatrix_ne_zero) k R
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact c.mem_lowRules.1 hR
  have hsum : D ≤ (c.lowRules.map fun R => ∑ i ∈ Finset.range k,
      (M ^ i • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum + D * 2⁻¹ := by
    refine (List.sum_le_sum hstep).trans ?_
    rw [List.sum_map_add, List.sum_map_mul_left, mul_assoc]
    gcongr
  have h2 : D * 2⁻¹ + D * 2⁻¹ = D := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hhalf : D * 2⁻¹ ≤ (c.lowRules.map fun R => ∑ i ∈ Finset.range k,
      (M ^ i • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum := by
    refine (ENNReal.add_le_add_iff_right (a := D * 2⁻¹)
      (ENNReal.mul_ne_top hDtop (by simp))).1 ?_
    rwa [h2]
  calc D = 2 * (D * 2⁻¹) := by rw [two_mul, h2]
    _ ≤ _ := by gcongr

/-- At a code of finite expected size some power of the mean matrix satisfies the condition of
`LinearOneCounterCode.sum_expectedSize_lowRules_le`. -/
theorem exists_mul_sum_lowRules_le
    (hfin : (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) :
    ∃ k : ℕ, ((c.nBd + 1 + k * c.rise : ℕ) : ℝ≥0∞) * (c.lowRules.map fun R =>
      ((oneCounter c.pattern).meanMatrix c.law.rows ^ k • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum ≤
        2⁻¹ := by
  set M := (oneCounter c.pattern).meanMatrix c.law.rows with hM
  let x : ℕ → ℝ≥0∞ := fun k => (c.lowRules.map fun R => (M ^ k • (1 : ℕ × Fin m → ℝ≥0∞)) R).sum
  have hanti : Antitone x := fun i j hij => List.sum_le_sum fun R _ =>
    NonnegKernel.IsExcessive.antitone_pow_smul c.meanMatrix_smul_one_le hij R
  have hs : ∑' k, x k ≠ ⊤ := by
    simp only [x]
    generalize c.lowRules = L
    induction L with
    | nil => simp
    | cons R L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ENNReal.tsum_add]
      exact ENNReal.add_ne_top.2 ⟨hfin R, ih⟩
  have h := ENNReal.iInf_mul_eq_zero_of_antitone hanti hs (c.nBd + 1) c.rise
  obtain ⟨k, hk⟩ := iInf_lt_iff.1 (h.trans_lt (show (0 : ℝ≥0∞) < 2⁻¹ by simp))
  exact ⟨2 * k, hk.le⟩

/-! ### The computable presentation, the code being the parameter -/

/-- The positions of the entries of a rule of a code, one for each production. -/
def entryEquiv (R : ℕ × Fin m) :
    (oneCounter c.pattern).Production R ≃ Fin (c.entries R).length :=
  (c.exists_productionEquiv R).choose

/-- A production has the references of its entry, and as probability the weight of its entry over
the total weight. -/
theorem entryEquiv_spec (R : ℕ × Fin m) (p : (oneCounter c.pattern).Production R) :
    (oneCounter c.pattern).mult R p = ((c.entries R).get (c.entryEquiv R p)).2.elim 0
        (fun S => Finsupp.single S 1) ∧
      c.law.rows R p = (((c.entries R).get (c.entryEquiv R p)).1 : ℝ≥0∞) /
        (((c.entries R).map Prod.fst).sum : ℕ) := by
  obtain ⟨t, -, ht, h⟩ := (c.exists_productionEquiv R).choose_spec
  exact ⟨(h p).1, by rw [← ht]; exact (h p).2⟩

/-- The reference lists of the productions of a rule, in the order of its entries. -/
def refLists (R : ℕ × Fin m) : List (List (ℕ × Fin m)) :=
  (c.entries R).map fun e => e.2.toList

theorem primrec₂_refLists : Primrec₂ (refLists (m := m)) := by
  have he : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) => z.1.entries z.2 :=
    primrec₂_entries
  have h : Primrec fun z : (LinearOneCounterCode m × (ℕ × Fin m)) ×
      (ℕ × Option (ℕ × Fin m)) => z.2.2.toList :=
    Primrec.optionToList.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_map he h.to₂

/-- The references of a production are the members of its reference list. -/
theorem mult_eq_sum_refLists (R : ℕ × Fin m) (p : (oneCounter c.pattern).Production R) :
    (oneCounter c.pattern).mult R p = (((c.refLists R).get
      (((c.entryEquiv R).trans (finCongr (List.length_map _).symm)) p)).map
        fun S => Finsupp.single S 1).sum := by
  rw [(c.entryEquiv_spec R p).1]
  have h : (c.refLists R).get (((c.entryEquiv R).trans (finCongr (List.length_map _).symm)) p) =
      ((c.entries R).get (c.entryEquiv R p)).2.toList := by
    simp only [refLists, List.get_eq_getElem, List.getElem_map]
    rfl
  rw [h]
  rcases ((c.entries R).get (c.entryEquiv R p)).2 with _ | S <;> simp

/-- **The computable presentation of the skeletons of the codes**, the code being the parameter: a
production is the position of its entry, and its list of references has at most one member. -/
def presentation :
    ComputablePresentation fun c : LinearOneCounterCode m => oneCounter c.pattern where
  refLists := refLists
  computable_rows := primrec₂_refLists.to_comp
  prodEquiv c R := (c.entryEquiv R).trans (finCongr (List.length_map _).symm)
  mult_eq c R p := c.mult_eq_sum_refLists R p

/-- The laws of the codes are a computable row of the presentation. -/
theorem isComputableRow_law :
    (presentation (m := m)).IsComputableRow fun c => c.law.rows := by
  refine ⟨fun c z => FracCode.div (FracCode.ofNat ((c.entries z.1).getD z.2 (0, none)).1)
    (FracCode.ofNat ((c.entries z.1).map Prod.fst).sum), Primrec.to_comp ?_, fun c R p => ?_⟩
  · have he : Primrec fun z : LinearOneCounterCode m × ((ℕ × Fin m) × ℕ) => z.1.entries z.2.1 :=
      primrec₂_entries.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    exact FracCode.primrec₂_div.comp
      (FracCode.primrec_ofNat.comp (Primrec.fst.comp
        ((Primrec.list_getD (0, none)).comp he (Primrec.snd.comp Primrec.snd))))
      (FracCode.primrec_ofNat.comp (Primrec.list_map_sum he (Primrec.fst.comp Primrec.snd).to₂))
  · refine (c.entryEquiv_spec R p).2.trans ?_
    beta_reduce
    rw [ENNReal.ofFracCode_div, ENNReal.ofFracCode_ofNat,
      ENNReal.ofFracCode_ofNat]
    congr 3
    exact (List.getD_eq_getElem _ _ (c.entryEquiv R p).isLt).symm

theorem primrec_lowRules : Primrec (lowRules (m := m)) :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_nBd))
    (Primrec.list_map (Primrec.const (List.finRange m))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

theorem primrec_rise : Primrec (rise (m := m)) := by
  have h : Primrec fun z : (LinearOneCounterCode m × (ℕ × Fin m)) ×
      (ℕ × Option (ℕ × Fin m)) => z.2.2.elim 0 Prod.fst :=
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
      (Primrec.fst.comp Primrec.snd).to₂).of_eq fun z => by
        obtain ⟨z, k, _ | S⟩ := z <;> rfl
  have he : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) => z.1.entries z.2 :=
    primrec₂_entries
  have hs : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) =>
      ((z.1.entries z.2).map fun e => e.2.elim 0 Prod.fst).sum := Primrec.list_map_sum he h.to₂
  exact Primrec.list_map_sum primrec_lowRules hs.to₂

/-- **The expected size along a computable family of codes of finite expected size** is a computable
family in the parameter and the rule. -/
theorem isComputable_expectedSize_comp {α : Type*} [Primcodable α] {g : α → LinearOneCounterCode m}
    (hg : Computable g)
    (hfin : ∀ a, (oneCounter (g a).pattern).HasFiniteExpectedSize (g a).law.rows) :
    ENNReal.IsComputable fun q : α × ℕ × Fin m =>
      (oneCounter (g q.1).pattern).expectedSize (g q.1).law.rows q.2 := by
  let P := (presentation (m := m)).comp hg
  have hQ : P.IsComputableRow fun a => (g a).law.rows := by
    obtain ⟨e, he, h⟩ := isComputableRow_law (m := m)
    exact ⟨fun a => e (g a), he.comp (hg.comp Computable.fst) Computable.snd, fun a => h (g a)⟩
  obtain ⟨s, hs, hval⟩ := P.exists_computable_expectedCharge_partialSum
    P.isComputableRow_unitCharge hQ
  have hs' : ∀ a n R, ENNReal.ofFracCode (s a (n, R)) = ∑ i ∈ Finset.range n,
      ((oneCounter (g a).pattern).meanMatrix (g a).law.rows ^ i •
        (1 : ℕ × Fin m → ℝ≥0∞)) R := fun a n R => by
    rw [hval, chargePerNode_unitCharge, Finset.sum_apply]
  -- the sums over the low rules of the partial sums and of the powers
  let A : α × ℕ → FracCode := fun z =>
    FracCode.sum ((g z.1).lowRules.map fun R => s z.1 (z.2, R))
  let B : α × ℕ → FracCode := fun z => FracCode.sum ((g z.1).lowRules.map fun R =>
    FracCode.sub (s z.1 (z.2 + 1, R)) (s z.1 (z.2, R)))
  have hL : Computable fun z : α × ℕ => (g z.1).lowRules :=
    primrec_lowRules.to_comp.comp (hg.comp Computable.fst)
  have h1 : Computable fun z : (α × ℕ) × (ℕ × Fin m) => s z.1.1 (z.1.2, z.2) :=
    hs.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have h2 : Computable fun z : (α × ℕ) × (ℕ × Fin m) => s z.1.1 (z.1.2 + 1, z.2) :=
    hs.comp (Computable.fst.comp Computable.fst)
      ((Computable.succ.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)
  have hA : Computable A := FracCode.primrec_sum.to_comp.comp (Computable.list_map hL h1.to₂)
  have hB : Computable B := FracCode.primrec_sum.to_comp.comp (Computable.list_map hL
    (FracCode.primrec₂_sub.to_comp.comp h2 h1).to₂)
  have hAv : ∀ a k, ENNReal.ofFracCode (A (a, k)) = ((g a).lowRules.map fun R =>
      ∑ i ∈ Finset.range k, ((oneCounter (g a).pattern).meanMatrix (g a).law.rows ^ i •
        (1 : ℕ × Fin m → ℝ≥0∞)) R).sum := fun a k => by
    simp only [A, ENNReal.ofFracCode_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun R _ => hs' a k R)
  have hBv : ∀ a k, ENNReal.ofFracCode (B (a, k)) = ((g a).lowRules.map fun R =>
      ((oneCounter (g a).pattern).meanMatrix (g a).law.rows ^ k •
        (1 : ℕ × Fin m → ℝ≥0∞)) R).sum := fun a k => by
    simp only [B, ENNReal.ofFracCode_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
    rw [Function.comp_apply, ENNReal.ofFracCode_sub, hs', hs', Finset.sum_range_succ,
      ENNReal.add_sub_cancel_left]
    refine ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top (hfin a R) ?_
    exact ENNReal.le_tsum (f := fun i => ((oneCounter (g a).pattern).meanMatrix (g a).law.rows ^ i •
        (1 : ℕ × Fin m → ℝ≥0∞)) R) i
  -- the search for a power and a natural bound
  let T : α → ℕ → Prop := fun a n =>
    ENNReal.ofFracCode (FracCode.mul (FracCode.ofNat ((g a).nBd + 1 + n.unpair.1 * (g a).rise))
      (B (a, n.unpair.1))) ≤ ENNReal.ofFracCode (some (1, 1)) ∧
    ENNReal.ofFracCode (FracCode.mul (FracCode.ofNat 2) (A (a, n.unpair.1))) ≤
      ENNReal.ofFracCode (FracCode.ofNat n.unpair.2)
  have hhalf : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  have hTex : ∀ a, ∃ n, T a n := fun a => by
    obtain ⟨k, hk⟩ := (g a).exists_mul_sum_lowRules_le (hfin a)
    have htop : ENNReal.ofFracCode (FracCode.mul (FracCode.ofNat 2) (A (a, k))) ≠ ⊤ := by
      rw [ENNReal.ofFracCode_mul, ENNReal.ofFracCode_ofNat, hAv]
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
      generalize (g a).lowRules = L
      induction L with
      | nil => simp
      | cons R L ih =>
        rw [List.map_cons, List.sum_cons]
        exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (hfin a R)
          (ENNReal.sum_le_tsum (f := fun i => ((oneCounter (g a).pattern).meanMatrix
            (g a).law.rows ^ i • (1 : ℕ × Fin m → ℝ≥0∞)) R) _), ih⟩
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt htop
    refine ⟨Nat.pair k N, ?_, ?_⟩
    · rw [Nat.unpair_pair, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_ofNat, hBv, hhalf]
      exact hk
    · rw [Nat.unpair_pair, ENNReal.ofFracCode_ofNat]
      exact hN.le
  have hTc : ComputablePred fun z : α × ℕ => T z.1 z.2 := by
    have hk : Computable fun z : α × ℕ => z.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hN : Computable fun z : α × ℕ => z.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hga : Computable fun z : α × ℕ => g z.1 := hg.comp Computable.fst
    have hle : ∀ {e d : α × ℕ → FracCode}, Computable e → Computable d →
        ComputablePred fun z => ENNReal.ofFracCode (e z) ≤ ENNReal.ofFracCode (d z) :=
      fun he hd => by
        obtain ⟨_, h⟩ := FracCode.primrecRel_ofFracCode_le
        exact ⟨fun _ => inferInstance, (h.to_comp.comp (he.pair hd)).of_eq fun _ =>
          decide_eq_decide.2 Iff.rfl⟩
    refine ComputablePred.and (hle ?_ (Computable.const _)) (hle ?_ ?_)
    · refine FracCode.primrec₂_mul.to_comp.comp (FracCode.primrec_ofNat.to_comp.comp ?_)
        (hB.comp (Computable.fst.pair hk))
      exact Primrec.nat_add.to_comp.comp
        (Computable.succ.comp (primrec_nBd.to_comp.comp hga))
        (Primrec.nat_mul.to_comp.comp hk (primrec_rise.to_comp.comp hga))
    · exact FracCode.primrec₂_mul.to_comp.comp (Computable.const _)
        (hA.comp (Computable.fst.pair hk))
    · exact FracCode.primrec_ofNat.to_comp.comp hN
  classical
  let C : α → ℕ := fun a => (Nat.find (hTex a)).unpair.2
  have hC : Computable C :=
    Computable.snd.comp (Computable.unpair.comp (Computable.find hTc hTex))
  have hCle : ∀ a R, (oneCounter (g a).pattern).expectedSize (g a).law.rows R ≤
      (C a : ℝ≥0∞) * ((R.1 + 1 : ℕ) : ℝ≥0∞) := fun a R => by
    have hT : T a (Nat.find (hTex a)) := Nat.find_spec (hTex a)
    change _ ≤ (((Nat.find (hTex a)).unpair.2 : ℕ) : ℝ≥0∞) * _
    generalize Nat.find (hTex a) = n at hT ⊢
    obtain ⟨hk, hN⟩ := hT
    rw [ENNReal.ofFracCode_mul, ENNReal.ofFracCode_ofNat, hBv, hhalf] at hk
    rw [ENNReal.ofFracCode_mul, ENNReal.ofFracCode_ofNat, ENNReal.ofFracCode_ofNat, hAv] at hN
    refine OneCounterPattern.expectedSize_le_mul_level_of_le (g a).isLawHomogeneous_law
      (g a).meanMatrix_smul_one_le (fun R hR => ?_) R
    refine (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.2
      ⟨R, (g a).mem_lowRules.2 hR, rfl⟩)).trans
      (((g a).sum_expectedSize_lowRules_le (hfin a) hk).trans ?_)
    exact_mod_cast hN
  have h := P.isComputable_expectedCharge_of_le_mul_level (Q := fun a => (g a).law)
    P.isComputableRow_unitCharge hQ (fun a => (g a).meanMatrix_smul_one_le) hfin hC
    (primrec_rise.to_comp.comp hg)
    (fun a R => by rw [expectedCharge_unitCharge]; exact hCle a R)
    fun a S T => (g a).level_le_of_meanMatrix_ne_zero
  simpa only [expectedCharge_unitCharge] using h

open Classical in
/-- **One algorithm computes the expected size of the linear one-counter laws**: the family that is
the expected size at a code of finite expected size, and `∞` at every other code, is a computable
family of points of `[0, ∞]` in the code and the rule. -/
theorem isComputable_expectedSize_ite :
    ENNReal.IsComputable fun q : LinearOneCounterCode m × ℕ × Fin m =>
      if (oneCounter q.1.pattern).HasFiniteExpectedSize q.1.law.rows then
        (oneCounter q.1.pattern).expectedSize q.1.law.rows q.2 else ⊤ := by
  by_cases h0 : ∃ c₀ : LinearOneCounterCode m,
      (oneCounter c₀.pattern).HasFiniteExpectedSize c₀.law.rows
  swap
  · push Not at h0
    simp only [h0, if_false]
    exact ENNReal.isComputable_ofFracCode (c := fun _ => none) (Computable.const _)
  obtain ⟨c₀, h0⟩ := h0
  obtain ⟨hd, hdc⟩ := computablePred_hasFiniteExpectedSize (m := m)
  let g : LinearOneCounterCode m → LinearOneCounterCode m := fun c =>
    bif decide ((oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) then c else c₀
  have hdc' : Computable fun c : LinearOneCounterCode m =>
      decide ((oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) :=
    hdc.of_eq fun _ => decide_eq_decide.2 Iff.rfl
  have hg : Computable g := Computable.cond hdc' Computable.id (Computable.const c₀)
  have hg1 : ∀ c : LinearOneCounterCode m,
      (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows → g c = c := fun c h => by
    change cond _ _ _ = _
    rw [decide_eq_true h, cond_true]
  have hgfin : ∀ c, (oneCounter (g c).pattern).HasFiniteExpectedSize (g c).law.rows := fun c => by
    by_cases h : (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows
    · rwa [hg1 c h]
    · have : g c = c₀ := by
        change cond _ _ _ = _
        rw [decide_eq_false h, cond_false]
      rwa [this]
  obtain ⟨⟨l, hl, hlv⟩, ⟨u, hu, huv⟩⟩ := isComputable_expectedSize_comp hg hgfin
  have hD : Computable fun z : (LinearOneCounterCode m × ℕ × Fin m) × ℕ =>
      decide ((oneCounter z.1.1.pattern).HasFiniteExpectedSize z.1.1.law.rows) :=
    hdc'.comp (Computable.fst.comp Computable.fst)
  refine ⟨⟨fun q n => bif decide ((oneCounter q.1.pattern).HasFiniteExpectedSize q.1.law.rows) then
      l q n else none, Computable.cond hD hl (Computable.const _), fun q => ?_⟩,
    ⟨fun q n => bif decide ((oneCounter q.1.pattern).HasFiniteExpectedSize q.1.law.rows) then
      u q n else none, Computable.cond hD hu (Computable.const _), fun q => ?_⟩⟩
  · by_cases h : (oneCounter q.1.pattern).HasFiniteExpectedSize q.1.law.rows
    · have := hlv q
      beta_reduce at this ⊢
      rw [hg1 q.1 h] at this
      rw [if_pos h, this]
      simp only [decide_eq_true h, cond_true]
    · simp [h]
  · by_cases h : (oneCounter q.1.pattern).HasFiniteExpectedSize q.1.law.rows
    · have := huv q
      beta_reduce at this ⊢
      rw [hg1 q.1 h] at this
      rw [if_pos h, this]
      simp only [decide_eq_true h, cond_true]
    · simp [h]

end LinearOneCounterCode

end PricedGrammars

end
