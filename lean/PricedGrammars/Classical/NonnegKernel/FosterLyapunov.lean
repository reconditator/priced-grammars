/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Group.Indicator
import PricedGrammars.Classical.NonnegKernel.SubharmonicPart
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# Foster–Lyapunov criteria for killed nonnegative kernels

Let `K` be a nonnegative kernel on a type `ι` with row masses at most one (`K 𝟙 ≤ 𝟙`), read as a
Markov chain killed at rate `1 − (K 𝟙)(i)` at `i`. The *survival probability*
`harmonicPart K 𝟙 = inf_n K^n 𝟙` is the probability that the chain is never killed. A
*Lyapunov function* is a function `V` into `[0, ∞)` whose sublevel sets `{V ≤ c}` are finite and
which `K` does not raise off an exceptional set `F` (`K V ≤ V` off `F`). This module proves the
four classical consequences in kernel form, with no path space:

* (i) at a finite `F`, if from every state the chain is killed with positive probability, then
  it is killed almost surely;
* (ii) recurrence: at a finite `F`, if from every state the chain enters `F` or is killed with
  positive probability, it does so almost surely;
* (iii) a strict drift `ε + K V ≤ V` off `F` bounds the expected entrance time into `F` by `V/ε`;
* (iv) a function `u` that `K` does not raise off `F` and that is at least `c` on `F` bounds the
  probability of entering `F` by `u/c`; at a kernel of row mass one the chain then avoids `F`
  forever with probability at least `1 − u/c`.

## Main results

* `NonnegKernel.harmonicPart_one_le_of_lyapunov` — the maximum principle: at `K 𝟙 ≤ 𝟙`, a
  finite-valued `V` with finite sublevel sets and `K V ≤ V` off a set `F` (any set), and every
  state killed eventually with positive probability, a bound `m` on the survival probability on
  `F` bounds it everywhere.
* `NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov` — (i): under the same hypotheses with `F`
  finite, the survival probability vanishes.
* `NonnegKernel.exists_lyapunov_harmonicPart_one_ne_zero` — the killing hypothesis of (i) cannot
  be dropped: a kernel on one state meeting every other hypothesis of (i) is never killed.
* `NonnegKernel.harmonicPart_one_eq_zero_of_le_of_lyapunov` — (i) with the drift read on a
  dominating kernel `U ≥ K` (`U V ≤ V` off `F`).
* `NonnegKernel.harmonicPart_taboo_one_eq_zero_of_lyapunov` — (ii): at `K 𝟙 ≤ 𝟙`, `V` as above,
  `F` finite, and from every state a positive probability of entering `F` or being killed
  (`∀ i, ∃ n, (taboo K F ^ n 𝟙)(i) < 1`), the probability of avoiding `F` at every step `n ≥ 1`
  without being killed vanishes.
* `NonnegKernel.mul_potential_taboo_one_le_of_drift` — (iii): `ε + K V ≤ V` off `F` gives
  `ε · E_i[τ_F] ≤ V(i)` off `F`, with `E_i[τ_F]` the potential of `𝟙` under the taboo kernel;
  `NonnegKernel.mul_potential_taboo_one_le_of_drift_of_mem` is the return-time bound on `F`.
* `NonnegKernel.mul_potential_taboo_hit_le_of_superharmonic` — (iv): `K u ≤ u` off `F` and
  `c ≤ u` on `F` give `c · P_i(enter F) ≤ u(i)` off `F`.
* `NonnegKernel.one_sub_div_le_harmonicPart_taboo_one`,
  `NonnegKernel.harmonicPart_taboo_one_pos_of_superharmonic` — (iv) at `K 𝟙 = 𝟙` and `c` finite
  and nonzero: the probability of avoiding `F` forever is at least `1 − u(i)/c` off `F`, hence
  positive where `u(i) < c`.

## Modeling decisions

* The chain is the kernel: "killed almost surely" is `harmonicPart K 𝟙 = 0`, the probability of
  avoiding `F` forever is `harmonicPart (taboo K F) 𝟙`, the expected entrance time is
  `potential (taboo K F) 𝟙` (the sum over `n` of the mass that avoids `F` at the steps
  `1, …, n`), and the entrance probability is `potential (taboo K F) (K 𝟙_F)` (first entrance at
  step `n + 1`). At a start in `F` these read the return to `F`.
* The killing hypothesis of (i) is pointwise and eventual: `∀ i, ∃ n, (K^n 𝟙)(i) < 1`, a power
  of the kernel with row mass below one at each state; no uniform bound is asked.
* The Lyapunov function takes values in `[0, ∞]`, is finite at every state, and its sublevel sets
  at finite levels are finite; its drift is read only off `F` and may be violated on `F`.
* Every statement is for an arbitrary index type; finiteness enters only through `F` and the
  sublevel sets.

## Scope

* The killing hypothesis of (i) cannot be dropped:
  `NonnegKernel.exists_lyapunov_harmonicPart_one_ne_zero` gives the identity kernel on one state,
  which meets every other hypothesis of (i) (with `V = 0` and `F = ∅`), fails the killing
  hypothesis, and is never killed.
* (iii) and (iv) bound expectations and probabilities from one side only; no positive
  recurrence, invariant measure or ergodic statement is made, and (iv)'s escape bound is stated
  at row mass one only.
* No converse (that a chain killed almost surely has a Lyapunov function) is proved here.

## References

* F. G. Foster, *On the stochastic matrices associated with certain queuing processes*,
  Ann. Math. Statist. 24 (1953), 355–360.
* S. Meyn and R. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge 2009,
  ch. 8 and 11.

## Tags

nonnegative kernel, Foster–Lyapunov criterion, drift condition, recurrence, killing, hitting time,
transience
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*}

/-! ## The maximum principle and almost-sure killing -/

/-- **The maximum principle for the survival probability**: let `K 𝟙 ≤ 𝟙`, let `V` be finite with
finite sublevel sets and `K V ≤ V` off `F`, and let every state be killed eventually with positive
probability. Then a bound `m` on the survival probability `inf_n K^n 𝟙` on `F` bounds it at every
state. -/
theorem harmonicPart_one_le_of_lyapunov {K : NonnegKernel ι} (hK : K • (1 : ι → ℝ≥0∞) ≤ 1)
    {V : ι → ℝ≥0∞} (hVfin : ∀ i, V i ≠ ⊤) (hV : ∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite)
    {F : Set ι} (hdrift : ∀ i ∉ F, (K • V) i ≤ V i)
    (hkill : ∀ i, ∃ n, (K ^ n • (1 : ι → ℝ≥0∞)) i < 1) {m : ℝ≥0∞}
    (hm : ∀ i ∈ F, harmonicPart K 1 i ≤ m) (i : ι) : harmonicPart K 1 i ≤ m := by
  set h := harmonicPart K 1 with hh_def
  have hfin1 : ∀ j, (K • (1 : ι → ℝ≥0∞)) j ≠ ⊤ :=
    fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (hK j)
  have hharm : K • h = h := isHarmonic_harmonicPart hK hfin1
  have hle1 : ∀ j, h j ≤ 1 := fun j => harmonicPart_le K 1 j
  have hlt1 : ∀ j, h j < 1 := fun j => by
    obtain ⟨n, hn⟩ := hkill j
    exact lt_of_le_of_lt (harmonicPart_le_pow_smul K 1 n j) hn
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → ∀ j, h j ≤ m + ε * V j := by
    intro ε hε0 hεtop
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ := hcon
    set T := {j | m + ε * V j < h j} with hT_def
    have hTfin : T.Finite := by
      refine (hV ε⁻¹ (ENNReal.inv_ne_top.2 hε0)).subset fun j hj => ?_
      have hj' : ε * V j < 1 := lt_of_le_of_lt le_add_self (lt_of_lt_of_le hj (hle1 j))
      change V j ≤ ε⁻¹
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]
      exact hj'.le
    obtain ⟨s0, hs0T, hs0max⟩ :=
      Set.exists_max_image T (fun j => h j - ε * V j) hTfin ⟨j0, hj0⟩
    set a := h s0 - ε * V s0 with ha_def
    have hma : m < a := lt_tsub_iff_right.2 hs0T
    have hbound : ∀ j, h j ≤ a + ε * V j := by
      intro j
      by_cases hj : j ∈ T
      · calc h j ≤ (h j - ε * V j) + ε * V j := le_tsub_add
          _ ≤ a + ε * V j := by gcongr; exact hs0max j hj
      · simp only [hT_def, Set.mem_ofPred_eq, not_lt] at hj
        exact hj.trans (by gcongr)
    have ha0 : a ≠ 0 := (lt_of_le_of_lt (zero_le) hma).ne'
    have hatop : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (hle1 s0))
    set S := {j | a + ε * V j ≤ h j} with hS_def
    have hsum : ∀ s, (K • fun j => a + ε * V j) s =
        a * (K • (1 : ι → ℝ≥0∞)) s + ε * (K • V) s := by
      intro s
      simp only [smul_apply, Pi.one_apply, mul_one, mul_add]
      rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      congr 1
      · exact tsum_congr fun j => mul_comm _ _
      · exact tsum_congr fun j => mul_left_comm _ _ _
    have hS : ∀ s ∈ S, (K • (1 : ι → ℝ≥0∞)) s = 1 ∧ ∀ j, K s j ≠ 0 → j ∈ S := by
      intro s hs
      have hsF : s ∉ F := fun hsF =>
        (not_le.2 hma) (le_self_add.trans (hs.trans (hm s hsF)))
      have hVs : ε * V s ≠ ⊤ := ENNReal.mul_ne_top hεtop (hVfin s)
      have hKV := hdrift s hsF
      have hchain : a + ε * V s ≤ a * (K • (1 : ι → ℝ≥0∞)) s + ε * V s :=
        calc a + ε * V s ≤ h s := hs
          _ = (K • h) s := by rw [hharm]
          _ ≤ (K • fun j => a + ε * V j) s := smul_mono_right K hbound s
          _ = a * (K • (1 : ι → ℝ≥0∞)) s + ε * (K • V) s := hsum s
          _ ≤ a * (K • (1 : ι → ℝ≥0∞)) s + ε * V s := by gcongr
      have hK1 : (K • (1 : ι → ℝ≥0∞)) s = 1 := by
        have h2 : a ≤ a * (K • (1 : ι → ℝ≥0∞)) s := (ENNReal.add_le_add_iff_right hVs).1 hchain
        refine le_antisymm (hK s) (not_lt.1 fun hlt => ?_)
        have h3 : a * (K • (1 : ι → ℝ≥0∞)) s < a * 1 :=
          ENNReal.mul_lt_mul_right ha0 hatop hlt
        rw [mul_one] at h3
        exact (not_le.2 h3) h2
      refine ⟨hK1, fun j hj => ?_⟩
      by_contra hjS
      simp only [hS_def, Set.mem_ofPred_eq, not_le] at hjS
      have hfinsum : (K • h) s ≠ ⊤ := by
        rw [hharm]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 s)
      have hKsj : K s j ≠ ⊤ := by
        refine ne_top_of_le_ne_top (hfin1 s) ?_
        rw [smul_apply]
        exact le_trans (by rw [Pi.one_apply, mul_one]) (ENNReal.le_tsum j)
      have hstrict : (K • h) s < (K • fun j => a + ε * V j) s :=
        ENNReal.tsum_lt_tsum hfinsum (fun k => by gcongr; exact hbound k)
          (ENNReal.mul_lt_mul_right hj hKsj hjS)
      have hupper : (K • fun j => a + ε * V j) s ≤ (K • h) s := by
        rw [hsum, hharm, hK1, mul_one]
        exact (by gcongr : a + ε * (K • V) s ≤ a + ε * V s).trans hs
      exact (not_lt.2 hupper) hstrict
    have hind : S.indicator (1 : ι → ℝ≥0∞) ≤ K • S.indicator 1 := by
      intro s
      by_cases hs : s ∈ S
      · obtain ⟨hK1, hsupp⟩ := hS s hs
        rw [Set.indicator_of_mem hs, Pi.one_apply, ← hK1]
        refine le_of_eq (tsum_congr fun j => ?_)
        by_cases hj : j ∈ S
        · rw [Set.indicator_of_mem hj]
        · have hz : K s j = 0 := by
            by_contra h0
            exact hj (hsupp j h0)
          rw [hz, zero_mul, zero_mul]
      · rw [Set.indicator_of_notMem hs]
        exact zero_le
    have hS1 : S.indicator (1 : ι → ℝ≥0∞) ≤ h :=
      le_harmonicPart_of_le_smul (Set.indicator_le_self _ _) hind
    have hs0S : s0 ∈ S := by
      change a + ε * V s0 ≤ h s0
      rw [ha_def, tsub_add_cancel_of_le (lt_of_le_of_lt le_add_self hs0T).le]
    have h1 := hS1 s0
    rw [Set.indicator_of_mem hs0S, Pi.one_apply] at h1
    exact (not_le.2 (hlt1 s0)) h1
  rcases eq_or_ne m ⊤ with hmt | _
  · rw [hmt]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hV1 : V i + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hVfin i, ENNReal.one_ne_top⟩
  have hV10 : V i + 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  have hε0 : (δ : ℝ≥0∞) / (V i + 1) ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨ENNReal.coe_ne_zero.2 hδ.ne', hV1⟩
  have hεtop : (δ : ℝ≥0∞) / (V i + 1) ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hV10
  calc h i ≤ m + (δ : ℝ≥0∞) / (V i + 1) * V i := key _ hε0 hεtop i
    _ ≤ m + δ := by
      gcongr
      calc (δ : ℝ≥0∞) / (V i + 1) * V i ≤ (δ : ℝ≥0∞) / (V i + 1) * (V i + 1) := by
            gcongr; exact le_self_add
        _ = δ := ENNReal.div_mul_cancel hV10 hV1

/-- **Foster–Lyapunov: killed almost surely.** Let `K 𝟙 ≤ 𝟙`, let `V` be finite with finite
sublevel sets and `K V ≤ V` off a finite set `F`, and let every state be killed eventually with
positive probability. Then the survival probability `inf_n K^n 𝟙` vanishes at every state. -/
theorem harmonicPart_one_eq_zero_of_lyapunov {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) {V : ι → ℝ≥0∞} (hVfin : ∀ i, V i ≠ ⊤)
    (hV : ∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite) {F : Set ι} (hF : F.Finite)
    (hdrift : ∀ i ∉ F, (K • V) i ≤ V i)
    (hkill : ∀ i, ∃ n, (K ^ n • (1 : ι → ℝ≥0∞)) i < 1) : harmonicPart K 1 = 0 := by
  set h := harmonicPart K 1 with hh_def
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · funext i
    refine le_antisymm ?_ (zero_le)
    exact harmonicPart_one_le_of_lyapunov hK hVfin hV hdrift hkill (m := 0)
      (by simp [hFe]) i
  obtain ⟨x0, hx0F, hx0max⟩ := Set.exists_max_image F h hF hFne
  have hle : ∀ i, h i ≤ h x0 :=
    harmonicPart_one_le_of_lyapunov hK hVfin hV hdrift hkill hx0max
  have hfin1 : ∀ j, (K • (1 : ι → ℝ≥0∞)) j ≠ ⊤ :=
    fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (hK j)
  have hharm : IsHarmonic K h := isHarmonic_harmonicPart hK hfin1
  have hlt1 : h x0 < 1 := by
    obtain ⟨n, hn⟩ := hkill x0
    exact lt_of_le_of_lt (harmonicPart_le_pow_smul K 1 n x0) hn
  have hx0 : h x0 = 0 := by
    by_contra hne
    have htop : h x0 ≠ ⊤ := ne_top_of_lt hlt1
    have hmul : h x0 ≤ h x0 * h x0 := by
      have hn : ∀ n, h x0 ≤ h x0 * (K ^ n • (1 : ι → ℝ≥0∞)) x0 := by
        intro n
        calc h x0 = (K ^ n • h) x0 := by rw [hharm.pow_smul n]
          _ ≤ (K ^ n • fun j => h x0 * (1 : ι → ℝ≥0∞) j) x0 :=
            smul_mono_right _ (fun j => by rw [Pi.one_apply, mul_one]; exact hle j) x0
          _ = h x0 * (K ^ n • (1 : ι → ℝ≥0∞)) x0 := pow_smul_const_mul_apply K n _ 1 x0
      calc h x0 ≤ ⨅ n, h x0 * (K ^ n • (1 : ι → ℝ≥0∞)) x0 := le_iInf hn
        _ = h x0 * h x0 := by
          rw [← ENNReal.mul_iInf_of_ne hne htop, hh_def, harmonicPart_apply]
    have h3 : h x0 * h x0 < h x0 * 1 := ENNReal.mul_lt_mul_right hne htop hlt1
    rw [mul_one] at h3
    exact (not_le.2 h3) hmul
  funext i
  exact le_antisymm ((hle i).trans hx0.le) (zero_le)

/-- **The killing hypothesis of the Foster–Lyapunov criterion cannot be dropped**: the identity
kernel on one state has row mass one, a finite Lyapunov function with finite sublevel sets and no
drift violation off the empty set, fails the killing hypothesis, and is never killed.

Kept, though the proof does not read it: that the level `c` of a sublevel set is finite, and that
the state lies off the set `F`, empty here. The witness lists what the criterion assumes, in the
words of the criterion. -/
theorem exists_lyapunov_harmonicPart_one_ne_zero :
    ∃ (K : NonnegKernel Unit) (V : Unit → ℝ≥0∞) (F : Set Unit),
      K • (1 : Unit → ℝ≥0∞) ≤ 1 ∧ (∀ i, V i ≠ ⊤) ∧ (∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite) ∧
      F.Finite ∧ (∀ i ∉ F, (K • V) i ≤ V i) ∧
      ¬ (∀ i, ∃ n, (K ^ n • (1 : Unit → ℝ≥0∞)) i < 1) ∧ harmonicPart K 1 ≠ 0 := by
  refine ⟨1, 0, ∅, by rw [one_smul], fun _ => ENNReal.zero_ne_top,
    fun _ _ => Set.toFinite _, Set.finite_empty, fun i _ => by rw [one_smul], ?_, ?_⟩
  · push Not
    exact ⟨(), fun n => by rw [one_pow, one_smul, Pi.one_apply]⟩
  · intro h
    have h0 := congrFun h ()
    rw [harmonicPart_apply] at h0
    simp only [one_pow, one_smul, Pi.one_apply, iInf_const, Pi.zero_apply] at h0
    exact one_ne_zero h0

/-- **Foster–Lyapunov with a dominating kernel**: `K ≤ U` entrywise, `K 𝟙 ≤ 𝟙`, `V` finite with
finite sublevel sets and `U V ≤ V` off a finite `F`, and every state killed eventually with
positive probability under `K`: the survival probability under `K` vanishes. -/
theorem harmonicPart_one_eq_zero_of_le_of_lyapunov {K U : NonnegKernel ι} (hKU : K ≤ U)
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) {V : ι → ℝ≥0∞} (hVfin : ∀ i, V i ≠ ⊤)
    (hV : ∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite) {F : Set ι} (hF : F.Finite)
    (hdrift : ∀ i ∉ F, (U • V) i ≤ V i)
    (hkill : ∀ i, ∃ n, (K ^ n • (1 : ι → ℝ≥0∞)) i < 1) : harmonicPart K 1 = 0 :=
  harmonicPart_one_eq_zero_of_lyapunov hK hVfin hV hF
    (fun i hi => (smul_mono_left hKU V i).trans (hdrift i hi)) hkill

/-! ## Recurrence -/

/-- **Foster–Lyapunov recurrence**: let `K 𝟙 ≤ 𝟙`, let `V` be finite with finite sublevel sets and
`K V ≤ V` off a finite set `F`, and let every state have positive probability of entering `F` or
being killed (`∀ i, ∃ n, (taboo K F ^ n 𝟙)(i) < 1`). Then the probability of avoiding `F` at every
step `n ≥ 1` without being killed vanishes. -/
theorem harmonicPart_taboo_one_eq_zero_of_lyapunov {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) {V : ι → ℝ≥0∞} (hVfin : ∀ i, V i ≠ ⊤)
    (hV : ∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite) {F : Set ι} (hF : F.Finite)
    (hdrift : ∀ i ∉ F, (K • V) i ≤ V i)
    (hkill : ∀ i, ∃ n, (taboo K F ^ n • (1 : ι → ℝ≥0∞)) i < 1) :
    harmonicPart (taboo K F) 1 = 0 :=
  harmonicPart_one_eq_zero_of_le_of_lyapunov (taboo_le K F)
    ((smul_mono_left (taboo_le K F) 1).trans hK) hVfin hV hF hdrift hkill

/-! ## Expected entrance times -/

/-- The potential of `c` times a function `d` is `c` times the potential of `d`. -/
theorem potential_const_mul (K : NonnegKernel ι) (c : ℝ≥0∞) (d : ι → ℝ≥0∞) (i : ι) :
    potential K (fun j => c * d j) i = c * potential K d i := by
  rw [potential_apply, potential_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => pow_smul_const_mul_apply K n c d i

/-- **The drift bound on the expected entrance time, as one supersolution**: if
`ε + (K V)(i) ≤ V(i)` off `F`, then `ε` times the potential of `𝟙` under the taboo kernel of `F`
is at most `V` off `F` and at most `ε + taboo K F V` on `F`. -/
theorem mul_potential_taboo_one_le_indicator {K : NonnegKernel ι} {V : ι → ℝ≥0∞} {F : Set ι}
    {ε : ℝ≥0∞} (hdrift : ∀ i ∉ F, ε + (K • V) i ≤ V i) (i : ι) :
    ε * potential (taboo K F) 1 i ≤
      (F.indicator (fun j => ε + (taboo K F • V) j) + Fᶜ.indicator V) i := by
  set W : ι → ℝ≥0∞ := F.indicator (fun j => ε + (taboo K F • V) j) + Fᶜ.indicator V with hW
  have hWin : ∀ j ∈ F, W j = ε + (taboo K F • V) j := fun j hj => by
    rw [hW, Pi.add_apply, Set.indicator_of_mem hj,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj), add_zero]
  have hWout : ∀ j ∉ F, W j = V j := fun j hj => by
    rw [hW, Pi.add_apply, Set.indicator_of_notMem hj, Set.indicator_of_mem (Set.mem_compl hj),
      zero_add]
  have hTW : taboo K F • W = taboo K F • V := by
    rw [taboo_smul_eq_smul_indicator_compl, taboo_smul_eq_smul_indicator_compl]
    congr 1
    funext j
    by_cases hj : j ∈ F
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj)]
    · rw [Set.indicator_of_mem (Set.mem_compl hj), Set.indicator_of_mem (Set.mem_compl hj),
        hWout j hj]
  have hsup : (fun _ => ε) + taboo K F • W ≤ W := by
    intro j
    rw [Pi.add_apply, hTW]
    by_cases hj : j ∈ F
    · rw [hWin j hj]
    · rw [hWout j hj]
      exact (by gcongr; exact smul_mono_left (taboo_le K F) V j :
        ε + (taboo K F • V) j ≤ ε + (K • V) j).trans (hdrift j hj)
  have hpot := potential_le_of_le (taboo K F) hsup i
  rw [← potential_const_mul]
  simpa only [Pi.one_apply, mul_one] using hpot

/-- **Foster's expected-entrance-time bound**: if `ε + (K V)(i) ≤ V(i)` at every `i ∉ F`, then at
every start `i ∉ F` the expected entrance time into `F` (killing counted as entrance), the potential
of `𝟙` under the taboo kernel of `F`, is, multiplied by `ε`, at most `V(i)`. -/
theorem mul_potential_taboo_one_le_of_drift {K : NonnegKernel ι} {V : ι → ℝ≥0∞} {F : Set ι}
    {ε : ℝ≥0∞} (hdrift : ∀ i ∉ F, ε + (K • V) i ≤ V i) {i : ι} (hi : i ∉ F) :
    ε * potential (taboo K F) 1 i ≤ V i := by
  have h := mul_potential_taboo_one_le_indicator hdrift i
  rwa [Pi.add_apply, Set.indicator_of_notMem hi, Set.indicator_of_mem (Set.mem_compl hi),
    zero_add] at h

/-- **Foster's return-time bound**: under the same drift, at a start `i ∈ F`, `ε` times the expected
return time to `F` is at most `ε + (taboo K F V)(i)`. -/
theorem mul_potential_taboo_one_le_of_drift_of_mem {K : NonnegKernel ι} {V : ι → ℝ≥0∞}
    {F : Set ι} {ε : ℝ≥0∞} (hdrift : ∀ i ∉ F, ε + (K • V) i ≤ V i) {i : ι} (hi : i ∈ F) :
    ε * potential (taboo K F) 1 i ≤ ε + (taboo K F • V) i := by
  have h := mul_potential_taboo_one_le_indicator hdrift i
  rwa [Pi.add_apply, Set.indicator_of_mem hi,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hi), add_zero] at h

/-! ## Entrance probabilities and escape -/

/-- **The superharmonic bound on the entrance probability**: if `K u ≤ u` off `F` and `c ≤ u` on
`F`, then at every start `i ∉ F`, `c` times the probability of entering `F`,
`potential (taboo K F) (K 𝟙_F)`, is at most `u(i)`. -/
theorem mul_potential_taboo_hit_le_of_superharmonic {K : NonnegKernel ι} {u : ι → ℝ≥0∞}
    {F : Set ι} {c : ℝ≥0∞} (hu : ∀ i ∉ F, (K • u) i ≤ u i) (hc : ∀ i ∈ F, c ≤ u i) {i : ι}
    (hi : i ∉ F) : c * potential (taboo K F) (K • F.indicator 1) i ≤ u i := by
  set W : ι → ℝ≥0∞ := F.indicator (K • u) + Fᶜ.indicator u with hW
  have hWin : ∀ j ∈ F, W j = (K • u) j := fun j hj => by
    rw [hW, Pi.add_apply, Set.indicator_of_mem hj,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj), add_zero]
  have hWout : ∀ j ∉ F, W j = u j := fun j hj => by
    rw [hW, Pi.add_apply, Set.indicator_of_notMem hj, Set.indicator_of_mem (Set.mem_compl hj),
      zero_add]
  have hTW : taboo K F • W = K • Fᶜ.indicator u := by
    rw [taboo_smul_eq_smul_indicator_compl]
    congr 1
    funext j
    by_cases hj : j ∈ F
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj)]
    · rw [Set.indicator_of_mem (Set.mem_compl hj), Set.indicator_of_mem (Set.mem_compl hj),
        hWout j hj]
  have hd : ∀ j, c * (K • F.indicator 1) j ≤ (K • F.indicator u) j := by
    intro j
    rw [← pow_one K, ← pow_smul_const_mul_apply]
    refine smul_mono_right _ (fun k => ?_) j
    by_cases hk : k ∈ F
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Pi.one_apply, mul_one]
      exact hc k hk
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, mul_zero]
  have hsup : (fun j => c * (K • F.indicator 1) j) + taboo K F • W ≤ W := by
    intro j
    rw [Pi.add_apply, hTW]
    have hKu : (K • F.indicator u) j + (K • Fᶜ.indicator u) j = (K • u) j := by
      rw [← Pi.add_apply, ← smul_add, Set.indicator_self_add_compl]
    calc c * (K • F.indicator 1) j + (K • Fᶜ.indicator u) j
        ≤ (K • F.indicator u) j + (K • Fᶜ.indicator u) j := by gcongr; exact hd j
      _ = (K • u) j := hKu
      _ ≤ W j := by
        by_cases hj : j ∈ F
        · rw [hWin j hj]
        · rw [hWout j hj]; exact hu j hj
  have hpot := potential_le_of_le (taboo K F) hsup i
  rw [potential_const_mul, hWout i hi] at hpot
  exact hpot

/-- **Escape at a kernel of row mass one**: let `K 𝟙 = 𝟙`, `K u ≤ u` off `F` and `c ≤ u` on `F`
with `c` finite and nonzero. At every start `i ∉ F` the probability of avoiding `F` forever,
`inf_n taboo K F ^ n 𝟙`, is at least `1 − u(i)/c`. -/
theorem one_sub_div_le_harmonicPart_taboo_one {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) = 1) {u : ι → ℝ≥0∞} {F : Set ι} {c : ℝ≥0∞}
    (hu : ∀ i ∉ F, (K • u) i ≤ u i) (hc : ∀ i ∈ F, c ≤ u i) (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    {i : ι} (hi : i ∉ F) : 1 - u i / c ≤ harmonicPart (taboo K F) 1 i := by
  have hsplit : (1 : ι → ℝ≥0∞) = K • F.indicator 1 + taboo K F • 1 := by
    rw [taboo_smul_eq_smul_indicator_compl, ← smul_add, Set.indicator_self_add_compl, hK]
  have hR := congrFun (potential_add_harmonicPart hsplit) i
  rw [Pi.add_apply, Pi.one_apply] at hR
  have hP := mul_potential_taboo_hit_le_of_superharmonic hu hc hi
  have hPle : potential (taboo K F) (K • F.indicator 1) i ≤ u i / c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), mul_comm]
    exact hP
  have hPtop : potential (taboo K F) (K • F.indicator 1) i ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hR ▸ le_self_add)
  calc 1 - u i / c ≤ 1 - potential (taboo K F) (K • F.indicator 1) i := tsub_le_tsub_left hPle 1
    _ = harmonicPart (taboo K F) 1 i := by
      rw [← hR, ENNReal.add_sub_cancel_left hPtop]

/-- **Transience from a superharmonic function**: at `K 𝟙 = 𝟙`, if `K u ≤ u` off `F`, `c ≤ u` on
`F` with `c` finite, and `u(i) < c` at a start `i ∉ F`, then the chain started at `i` avoids `F`
forever with positive probability. -/
theorem harmonicPart_taboo_one_pos_of_superharmonic {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) = 1) {u : ι → ℝ≥0∞} {F : Set ι} {c : ℝ≥0∞}
    (hu : ∀ i ∉ F, (K • u) i ≤ u i) (hc : ∀ i ∈ F, c ≤ u i) (hctop : c ≠ ⊤) {i : ι}
    (hi : i ∉ F) (hui : u i < c) : 0 < harmonicPart (taboo K F) 1 i := by
  have hc0 : c ≠ 0 := (lt_of_le_of_lt (zero_le) hui).ne'
  refine lt_of_lt_of_le ?_ (one_sub_div_le_harmonicPart_taboo_one hK hu hc hc0 hctop hi)
  rw [tsub_pos_iff_lt, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop), one_mul]
  exact hui

end NonnegKernel

end
