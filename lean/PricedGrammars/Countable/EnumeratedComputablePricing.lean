/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Countable.RuleCutLowerEnd
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The solved charge on an enumerated presentation: the lower half and computability

On an enumerated presentation (`CountableSkeleton.EnumeratedPresentation`) a rule may have
infinitely many productions. At stage `N` the productions numbered at most `N` are kept and the
dropped tail of every rule is replaced by one terminal production, the tail stop, at a charge `c` at
most every charge and at a share that is an upper approximation of the share scale less the kept
share scale. These finite skeletons are presented computably; the iterates from zero of their
charged operators, taken along the diagonal, increase to the solved charge. So with the charge and
the shares computable rows, at finite share scale, under a charge floor given as a code, with the
share scale upper semicomputable, the solved charge is lower semicomputable; with the upper half
(`EnumeratedPresentation.isUpperSemicomputable_chargedLfp`) at unnormalised shares of share scale at
most one, it is computable.

## Main definitions

* `CountableSkeleton.ComputablePresentation.withTailStop` — the computable presentation of the
  skeletons with a tail stop: the tail stop comes first at every rule, with no reference.
* `CountableSkeleton.EnumeratedPresentation.lowerCutCharge`, `lowerCutShares` — the charge and the
  shares on the cut skeleton with a tail stop: the tail stop carries the charge `g a` and the
  share `τ (a, N) R`.

## Main results

* `CountableSkeleton.iSup_iterate_zero_eq_chargedLfp_of_tailStop` — on every countable skeleton, at
  shares of finite share scale, with `0 < c ≤ γ(p)` at every production, along increasing kept sets
  exhausting every rule: monotone operators whose reciprocal is that of the operator with a tail
  stop at the kept set `A_n` plus `ε_n/c`, with `ε_n` antitone of infimum zero, have diagonal
  iterates from zero increasing to the solved charge.
* `CountableSkeleton.ComputablePresentation.isComputableRow_withTailStop` — a row of the
  presentation with a tail stop is computable when its tail stop value is named by a computable
  code and its other values form a computable row.
* `CountableSkeleton.EnumeratedPresentation.inv_lowerCut_chargedPhiAtShares` — the reciprocal of
  the operator of the cut skeleton with a tail stop is the series over the kept productions plus
  the tail stop's share over its charge.
* `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_chargedLfp` — with the charge and
  the shares computable rows, a charge floor given by a computable, positive, finite fraction code
  at every parameter, finite share scale, and the share scale upper semicomputable uniformly in
  the parameter and the rule: the solved charge is lower semicomputable, uniformly in the
  parameter and the rule. No productivity.
* `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp` — adding unnormalised shares
  and share scale at most one: the solved charge is computable, uniformly in the parameter and the
  rule.
* `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp_of_isShareProfile` — at share
  profiles the share scale is one, so the share scale hypothesis is met: the solved charge is
  computable.

## Modeling decisions

* **The floor as data.** The tail stop's charge must be presented as a code, so the floor is a
  fraction code `cf a`, computable in the parameter, positive and finite, at most every charge of `G
  a`. The upper half reads no floor value; the lower half reads it.
* **The share scale from above.** The tail stop's share at stage `N` is the running minimum of the
  first `N + 1` upper codes of the share scale, less the kept share scale (truncated subtraction of
  codes). It lies above the tail share, so the stage's operator lies below the charged operator,
  and it tends to zero above the tail share, so the diagonal iterates reach the solved charge.
* **The library's tail stop.** The skeleton with a tail stop is `CountableSkeleton.withTailStop`;
  the comparison runs through the operator with a tail stop at the exact tail share
  (`CountableSkeleton.tailStopShares`), whose reciprocal differs from the stage's by `ε_n/c`.

## Scope

* The lower half reads the floor as a computable code and the share scale as upper semicomputable;
  neither is derived here from the other data. Without the share scale known from above the lower
  half fails (`EnumeratedShareScaleWitness.manyTerminals_chargedLfp_not_isLowerSemicomputable`: a
  rule of terminal productions at the unit charge whose share scale is only lower semicomputable),
  and so it does without a computable floor code
  (`CountableSkeleton.EnumeratedFloorCodeWitness.floorCode_chargedLfp_not_isLowerSemicomputable`).
* The computable form also needs the upper half's hypotheses: unnormalised shares and share scale
  at most one at every rule.
* Rational data only, through fraction codes; no rate of convergence and no modulus is given.

## Tags

countable skeleton, enumerated presentation, infinitely many productions, tail stop, rule cut,
solved charge, lower semicomputable, computable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The diagonal iterates of the lower systems with an enlarged tail stop increase to the solved
charge**: on every countable skeleton, at shares of finite share scale at every rule, with
`0 < c ≤ γ(p)` at every production, along an increasing family of kept sets exhausting every
rule's productions, let `Ψ_n` be monotone operators whose reciprocal is the reciprocal of the
operator with a tail stop at `(A_n, c)` plus `ε_n(R)/c`, with `ε_n` antitone in `n` and of infimum
zero at every rule. Then `Ψ_n^n(0)` increases in `n`, lies below `Γ̄_m`, and its supremum is
`Γ̄_m`. -/
theorem iSup_iterate_zero_eq_chargedLfp_of_tailStop {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≠ ⊤) {c : ℝ≥0}
    (hc0 : 0 < c) (hc : ∀ R p, c ≤ γ R p) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R)
    {ε : ℕ → V → ℝ≥0∞} (hε : Antitone ε) (hε0 : ∀ R, ⨅ n, ε n R = 0)
    (Ψ : ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞))
    (hΨ : ∀ n x R, (Ψ n x R)⁻¹ = (G.withTailStop.chargedPhiAtShares
      (G.tailStopCharge γ fun _ ↦ c) (G.tailStopShares m (A n)) x R)⁻¹ + ε n R / c) :
    (Monotone fun n ↦ (Ψ n)^[n] 0) ∧ (∀ n, (Ψ n)^[n] 0 ≤ G.chargedLfp γ m) ∧
      ⨆ n, (Ψ n)^[n] 0 = G.chargedLfp γ m := by
  set L := fun n ↦ G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ fun _ ↦ c)
    (G.tailStopShares m (A n)) with hLdef
  have hRF : G.HasPositiveRuleFloor γ m :=
    HasPerRuleChargeFloor.hasPositiveRuleFloor (fun R ↦ ⟨c, hc0, hc R⟩) hms
  have hc0' : ((c : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc0.ne'
  have hLmono : ∀ n n', n ≤ n' → ∀ x, L n x ≤ L n' x := fun n n' h x ↦
    withTailStop_chargedPhiAtShares_mono (hA n n' h) le_rfl (fun R p _ ↦ hc R p) x
  have hLΦ : ∀ n x, L n x ≤ G.chargedPhiAtShares γ m x := fun n x ↦ by
    rw [← withTailStop_chargedPhiAtShares_univ γ m (fun _ ↦ c) x]
    exact withTailStop_chargedPhiAtShares_mono (fun R ↦ Set.subset_univ _) le_rfl
      (fun R p _ ↦ hc R p) x
  have hΨL : ∀ n x, Ψ n x ≤ L n x := fun n x R ↦ by
    rw [← ENNReal.inv_le_inv, hΨ]
    exact le_self_add
  have hΨmono : ∀ n n', n ≤ n' → ∀ x, Ψ n x ≤ Ψ n' x := fun n n' h x R ↦ by
    rw [← ENNReal.inv_le_inv, hΨ, hΨ]
    exact add_le_add (ENNReal.inv_le_inv.mpr (hLmono n n' h x R))
      (ENNReal.div_le_div_right (hε h R) _)
  set y := fun n ↦ (Ψ n)^[n] 0 with hydef
  have hymono : Monotone y := fun n n' h ↦
    (Monotone.iterate_le_of_le (Ψ n).monotone (fun x ↦ hΨmono n n' h x) n 0).trans
      ((Ψ n').monotone.monotone_iterate_of_le_map bot_le h)
  have hyle : ∀ n, y n ≤ G.chargedLfp γ m := fun n ↦ by
    refine (Monotone.iterate_le_of_le (Ψ n).monotone
      (fun x ↦ (hΨL n x).trans (hLΦ n x)) n 0).trans ?_
    rw [chargedLfp_eq_iSup_iterate hRF]
    exact le_iSup (fun k ↦ (G.chargedPhiAtShares γ m)^[k] 0) n
  refine ⟨hymono, hyle, le_antisymm (iSup_le hyle) ?_⟩
  set s := ⨆ n, y n with hsdef
  refine chargedLfp_le_of_isSupersolution ?_
  change G.chargedPhiAtShares γ m s ≤ s
  rw [hsdef, chargedPhiAtShares_iSup hRF hymono]
  refine iSup_le fun n R ↦ ?_
  have hstep : ∀ j, n ≤ j → (s R)⁻¹ ≤ (L j (y n) R)⁻¹ + ε j R / c := fun j hj ↦ by
    rw [← hΨ]
    refine ENNReal.inv_le_inv.mpr ?_
    calc Ψ j (y n) R ≤ Ψ (j + 1) (y j) R :=
          (hΨmono j (j + 1) (Nat.le_succ j) _).trans ((Ψ (j + 1)).monotone (hymono hj)) R
      _ ≤ Ψ (j + 1) ((Ψ (j + 1))^[j] 0) R := (Ψ (j + 1)).monotone
          (Monotone.iterate_le_of_le (Ψ j).monotone (fun x ↦ hΨmono j (j + 1) j.le_succ x) j 0) R
      _ = y (j + 1) R := by simp only [hydef, Function.iterate_succ_apply']
      _ ≤ s R := le_iSup (fun k ↦ y k R) (j + 1) |>.trans_eq (iSup_apply ..).symm
  have hlimL : Tendsto (fun j ↦ (L j (y n) R)⁻¹) atTop
      (𝓝 (∑' p, m R p / G.prodCharge γ (y n) p)) := by
    simp only [hLdef, inv_withTailStop_chargedPhiAtShares_apply]
    refine ENNReal.tendsto_tsum_of_dominated_convergence
      (b := fun p ↦ m R p / c + m R p / c) ?_ ?_ ?_
    · rw [ENNReal.tsum_add]
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hms R) (ENNReal.inv_ne_top.2 hc0'),
        ENNReal.mul_ne_top (hms R) (ENNReal.inv_ne_top.2 hc0')⟩
    · refine Eventually.of_forall fun j p ↦ add_le_add ?_ ?_
      · exact ENNReal.div_le_div (keptShares_le _ _ _ _)
          ((ENNReal.coe_le_coe.mpr (hc R p)).trans (le_prodCharge γ _ p))
      · exact ENNReal.div_le_div_right (Set.indicator_le_self _ _ _) _
    · intro p
      obtain ⟨Np, hNp⟩ := hex R p
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop Np).mono fun j hj ↦ ?_)
      have hpj : p ∈ A j R := hA Np j hj R hNp
      simp [keptShares_apply, hpj]
  have hlimε : Tendsto (fun j ↦ ε j R / c) atTop (𝓝 0) := by
    have h := tendsto_atTop_iInf fun _ _ h ↦ hε h R
    rw [hε0 R] at h
    simpa using ENNReal.Tendsto.div_const h (Or.inr hc0')
  have hle := ge_of_tendsto (by simpa using hlimL.add hlimε)
    ((eventually_ge_atTop n).mono hstep)
  rw [chargedPhiAtShares_apply]
  exact ENNReal.inv_le_iff_inv_le.mpr hle

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (P : ComputablePresentation G)

/-- **The computable presentation of the skeletons with a tail stop**: at every rule the tail
stop production comes first, with no reference, followed by the productions of the rule in the
order of `P`. -/
def withTailStop : ComputablePresentation fun a ↦ (G a).withTailStop where
  refLists a R := [] :: P.refLists a R
  computable_rows := (Computable.list_cons.comp (Computable.const [])
    (P.computable_rows.comp Computable.fst Computable.snd)).to₂
  prodEquiv a R := (Equiv.refl (Option ((G a).Production R))).trans
    ((Equiv.optionCongr (P.prodEquiv a R)).trans
      ((finSuccEquiv _).symm.trans (finCongr (by simp))))
  mult_eq a R o := by
    cases o with
    | none => rfl
    | some p =>
      change (G a).mult R p = _
      rw [P.mult_eq]
      rfl

/-- **A computable row with a tail stop**: a function on the productions with a tail stop whose
value at the tail stop is named by a fraction code computable in the parameter and the rule, and
whose value at the other productions is a computable row of `P`, is a computable row of the
presentation with a tail stop. -/
theorem isComputableRow_withTailStop {f : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hf : P.IsComputableRow f) {s : α → V → FracCode} (hs : Computable₂ s)
    {F : ∀ a R, (G a).withTailStop.Production R → ℝ≥0∞}
    (hnone : ∀ a R, F a R none = ENNReal.ofFracCode (s a R))
    (hsome : ∀ a R p, F a R (some p) = f a R p) :
    P.withTailStop.IsComputableRow F := by
  obtain ⟨c, hc, hval⟩ := hf
  refine ⟨fun a Rk ↦ Nat.casesOn Rk.2 (s a Rk.1) fun k ↦ c a (Rk.1, k), ?_, fun a R o ↦ ?_⟩
  · exact (Computable.nat_casesOn (Computable.snd.comp Computable.snd)
      (hs.comp Computable.fst (Computable.fst.comp Computable.snd))
      (hc.comp (Computable.fst.comp Computable.fst)
        ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
          Computable.snd)).to₂).to₂
  · cases o with
    | none => exact hnone a R
    | some p => exact (hsome a R p).trans (hval a R p)

end ComputablePresentation

namespace EnumeratedPresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-- The charge on the cut skeleton with a tail stop: the charge of the cut skeleton, and `g a` at
the tail stop of every rule. -/
def lowerCutCharge (γ : ∀ a R, (G a).Production R → ℝ≥0) (g : α → ℝ≥0) (q : α × ℕ) :
    ∀ R, (E.cutSkeleton q).withTailStop.Production R → ℝ≥0 :=
  (E.cutSkeleton q).tailStopCharge (E.cutCharge γ q) fun _ ↦ g q.1

/-- The shares on the cut skeleton with a tail stop: the shares of the cut skeleton, and
`τ q R` at the tail stop of the rule `R`. -/
def lowerCutShares (m : ∀ a R, (G a).Production R → ℝ≥0∞) (τ : α × ℕ → V → ℝ≥0∞)
    (q : α × ℕ) : ∀ R, (E.cutSkeleton q).withTailStop.Production R → ℝ≥0∞ :=
  fun R o ↦ Option.elim o (τ q R) (E.cutShares m q R)

/-- **The operator of the cut skeleton with a tail stop**: at stage `N` its reciprocal is the
series over the productions numbered at most `N` plus the tail stop's share over its charge,
`Σ_{p ∈ A_N(R)} m_p/γ_x(p) + τ(R)/g`. -/
theorem inv_lowerCut_chargedPhiAtShares (γ : ∀ a R, (G a).Production R → ℝ≥0) (g : α → ℝ≥0)
    (m : ∀ a R, (G a).Production R → ℝ≥0∞) (τ : α × ℕ → V → ℝ≥0∞) (q : α × ℕ)
    (x : V → ℝ≥0∞) (R : V) :
    ((E.cutSkeleton q).withTailStop.chargedPhiAtShares (E.lowerCutCharge γ g q)
        (E.lowerCutShares m τ q) x R)⁻¹ =
      ∑' p, (G q.1).keptShares (m q.1) (E.keptSet q.1 q.2) R p /
        (G q.1).prodCharge (γ q.1) x p + τ q R / g q.1 := by
  have h := congrArg Inv.inv (congrFun (E.cutSkeleton_chargedPhiAtShares γ m q x) R)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, inv_inv, inv_inv] at h
  rw [chargedPhiAtShares_apply, inv_inv]
  refine (ENNReal.tsum_option (α := (E.cutSkeleton q).Production R) _).trans ?_
  rw [add_comm, ← h]
  congr 1
  simp [lowerCutShares, lowerCutCharge, tailStopCharge, prodCharge, withTailStop]

/-- The share scale of the kept shares at stage `N` is the sum of the cut skeleton's shares over
the positions `0, …, N`. -/
theorem shareScale_keptShares_keptSet (m : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ)
    (R : V) :
    (G q.1).shareScale ((G q.1).keptShares (m q.1) (E.keptSet q.1 q.2)) R =
      ∑ k : Fin (q.2 + 1), E.cutShares m q R k := by
  have h := congrArg Inv.inv
    (congrFun (E.cutSkeleton_chargedPhiAtShares (fun _ _ _ ↦ 1) m q 0) R)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, inv_inv, inv_inv] at h
  simp only [prodCharge, cutCharge, dite_eq_ite, ite_self, ENNReal.coe_one, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, div_one, tsum_fintype, shareScale_apply] at h ⊢
  exact h.symm

/-- **The solved charge is lower semicomputable on an enumerated presentation**: with the charge
and the shares computable rows, under a charge floor given at every parameter by a fraction code
computable in the parameter, positive and finite, at shares of finite share scale at every rule,
with the share scale upper semicomputable uniformly in the parameter and the rule, the solved
charge is lower semicomputable, uniformly in the parameter and the rule. No productivity; a rule
may have infinitely many productions. The approximants are the iterates from zero of the cut
skeletons with a tail stop at the floor's charge, whose share is an upper approximation of the
share scale less the kept share scale. -/
theorem isLowerSemicomputable_chargedLfp {γ : ∀ a R, (G a).Production R → ℝ≥0}
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≠ ⊤)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  obtain ⟨u, hu, hueq⟩ := hus
  -- the running minimum of the upper codes of the share scale
  set U : α × V → ℕ → FracCode := fun q n ↦ Nat.rec (motive := fun _ ↦ FracCode) (u q 0)
    (fun k acc ↦ FracCode.min acc (u q (k + 1))) n with hUdef
  have hUc : Computable₂ U :=
    (Computable.nat_rec Computable.snd (hu.comp Computable.fst (Computable.const 0))
      (FracCode.primrec₂_min.to_comp.comp (Computable.snd.comp Computable.snd)
        (hu.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).to₂
  have hUsucc : ∀ q n, ENNReal.ofFracCode (U q (n + 1)) =
      min (ENNReal.ofFracCode (U q n)) (ENNReal.ofFracCode (u q (n + 1))) := fun q n ↦
    ENNReal.ofFracCode_min _ _
  have hUanti : ∀ q, Antitone fun n ↦ ENNReal.ofFracCode (U q n) := fun q ↦
    antitone_nat_of_succ_le fun n ↦ by rw [hUsucc]; exact min_le_left _ _
  have hUle : ∀ q n, ENNReal.ofFracCode (U q n) ≤ ENNReal.ofFracCode (u q n) := by
    intro q n
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hUsucc]; exact min_le_right _ _
  have hueq' : ∀ q, (G q.1).shareScale (m q.1) q.2 = ⨅ n, ENNReal.ofFracCode (u q n) := hueq
  have hUge : ∀ q n, (G q.1).shareScale (m q.1) q.2 ≤ ENNReal.ofFracCode (U q n) := by
    intro q n
    induction n with
    | zero => rw [hueq' q]; exact iInf_le _ 0
    | succ n ih => rw [hUsucc]; exact le_min ih ((hueq' q).trans_le (iInf_le _ _))
  have hUinf : ∀ q, ⨅ n, ENNReal.ofFracCode (U q n) = (G q.1).shareScale (m q.1) q.2 :=
    fun q ↦ le_antisymm ((iInf_mono (hUle q)).trans (hueq' q).ge) (le_iInf (hUge q))
  -- the codes of the kept share scale
  obtain ⟨cs, hcs, hcsv⟩ := E.isComputableRow_cutShares hm
  set Kc : α × ℕ → V → FracCode := fun q R ↦
    FracCode.sum ((List.range (q.2 + 1)).map fun k ↦ cs q (R, k)) with hKcdef
  have hKc : Computable₂ Kc :=
    (FracCode.primrec_sum.to_comp.comp (Computable.list_map
      (Primrec.list_range.to_comp.comp
        (Computable.succ.comp (Computable.snd.comp Computable.fst)))
      (hcs.comp (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂)).to₂
  have hKv : ∀ q R, ENNReal.ofFracCode (Kc q R) =
      (G q.1).shareScale ((G q.1).keptShares (m q.1) (E.keptSet q.1 q.2)) R := by
    intro q R
    rw [E.shareScale_keptShares_keptSet m q R, hKcdef, ENNReal.ofFracCode_sum, List.map_map]
    simp_rw [hcsv q R]
    have hlist : ∀ (f : ℕ → ℝ≥0∞) n, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
      intro f n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
    rw [hlist, ← Fin.sum_univ_eq_sum_range]
    rfl
  -- the tail stop's share and charge
  set τ : α × ℕ → V → ℝ≥0∞ := fun q R ↦
    ENNReal.ofFracCode (FracCode.sub (U (q.1, R) q.2) (Kc q R)) with hτdef
  set g : α → ℝ≥0 := fun a ↦ (ENNReal.ofFracCode (cf a)).toNNReal with hgdef
  have hg : ∀ a, (g a : ℝ≥0∞) = ENNReal.ofFracCode (cf a) := fun a ↦ ENNReal.coe_toNNReal (hct a)
  -- the presentation of the cut skeletons with a tail stop and its iterates from zero
  have hrowγ : E.cutPresentation.withTailStop.IsComputableRow
      fun q R o ↦ (E.lowerCutCharge γ g q R o : ℝ≥0∞) :=
    E.cutPresentation.isComputableRow_withTailStop (E.isComputableRow_cutCharge hγ)
      (s := fun q _ ↦ cf q.1) (hcf.comp (Computable.fst.comp Computable.fst)).to₂
      (fun q _ ↦ hg q.1) fun _ _ _ ↦ rfl
  have hrowm : E.cutPresentation.withTailStop.IsComputableRow (E.lowerCutShares m τ) :=
    E.cutPresentation.isComputableRow_withTailStop (E.isComputableRow_cutShares hm)
      (s := fun q R ↦ FracCode.sub (U (q.1, R) q.2) (Kc q R))
      (FracCode.primrec₂_sub.to_comp.comp
        (hUc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
          (Computable.snd.comp Computable.fst))
        (hKc.comp Computable.fst Computable.snd)).to₂
      (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  obtain ⟨cc, hcc, hccv⟩ :=
    E.cutPresentation.withTailStop.exists_computable_iterate_zero hrowγ hrowm
  refine ⟨fun q n ↦ cc (q.1, n) (n, q.2), ?_, fun q ↦ ?_⟩
  · exact hcc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  obtain ⟨a, R⟩ := q
  have hga : 0 < g a := ENNReal.toNNReal_pos (hc0 a) (hct a)
  have hgγ : ∀ R p, g a ≤ γ a R p := fun R p ↦
    ENNReal.coe_le_coe.mp ((hg a).trans_le (hc a R p))
  have hεanti : Antitone fun n R ↦ ENNReal.ofFracCode (U (a, R) n) - (G a).shareScale (m a) R :=
    fun n n' h R ↦ tsub_le_tsub_right (hUanti (a, R) h) _
  have hε0 : ∀ R, ⨅ n, (ENNReal.ofFracCode (U (a, R) n) - (G a).shareScale (m a) R) = 0 :=
    fun R ↦ by rw [← ENNReal.iInf_sub, hUinf (a, R), tsub_self]
  have hΨ : ∀ n x R, ((E.cutSkeleton (a, n)).withTailStop.chargedPhiAtShares
      (E.lowerCutCharge γ g (a, n)) (E.lowerCutShares m τ (a, n)) x R)⁻¹ =
      ((G a).withTailStop.chargedPhiAtShares ((G a).tailStopCharge (γ a) fun _ ↦ g a)
        ((G a).tailStopShares (m a) (E.keptSet a n)) x R)⁻¹ +
        (ENNReal.ofFracCode (U (a, R) n) - (G a).shareScale (m a) R) / g a := by
    intro n x R
    rw [E.inv_lowerCut_chargedPhiAtShares, withTailStop_chargedPhiAtShares_apply, inv_inv,
      add_assoc, ← ENNReal.add_div]
    congr 2
    have hK := shareScale_keptShares_add_tailShare (m a) (E.keptSet a n) R
    have hKle : (G a).shareScale ((G a).keptShares (m a) (E.keptSet a n)) R ≤
        (G a).shareScale (m a) R := shareScale_keptShares_le _ _ R
    have hKtop := ne_top_of_le_ne_top (hms a R) hKle
    rw [hτdef]
    simp only [ENNReal.ofFracCode_sub, hKv (a, n) R]
    rw [ENNReal.eq_sub_of_add_eq hKtop ((add_comm _ _).trans hK), add_comm,
      tsub_add_tsub_cancel (hUge (a, R) n) hKle]
  have key := (iSup_iterate_zero_eq_chargedLfp_of_tailStop (hms a) hga hgγ
    (fun _ _ h R ↦ E.keptSet_mono a h R) (E.exists_mem_keptSet a) hεanti hε0 _ hΨ).2.2
  change (G a).chargedLfp (γ a) (m a) R = ⨆ n, ENNReal.ofFracCode (cc (a, n) (n, R))
  rw [← key, iSup_apply]
  exact iSup_congr fun n ↦ (hccv (a, n) n R).symm

/-- **The solved charge is computable on an enumerated presentation**: with the charge and the
shares computable rows, at unnormalised shares of share scale at most one at every rule, under a
charge floor given at every parameter by a fraction code computable in the parameter, positive
and finite, and with the share scale upper semicomputable uniformly in the parameter and the rule,
the solved charge is computable, uniformly in the parameter and the rule. -/
theorem isComputable_chargedLfp {γ : ∀ a R, (G a).Production R → ℝ≥0}
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  refine ⟨E.isLowerSemicomputable_chargedLfp hγ hm hcf hc0 hct hc
    (fun a R ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hms a R)) hus,
    E.isUpperSemicomputable_chargedLfp hγ hm hm' (fun a ↦ ?_) hms⟩
  refine ⟨(ENNReal.ofFracCode (cf a)).toNNReal, ENNReal.toNNReal_pos (hc0 a) (hct a),
    fun R p ↦ ?_⟩
  exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal (hct a)).trans_le (hc a R p))

/-- **The solved charge is computable on an enumerated presentation at share profiles**: with the
charge and the shares computable rows, at a share profile in every skeleton of the family, under a
charge floor given at every parameter by a fraction code computable in the parameter, positive
and finite, the solved charge is computable, uniformly in the parameter and the rule. -/
theorem isComputable_chargedLfp_of_isShareProfile {γ : ∀ a R, (G a).Production R → ℝ≥0}
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hsp : ∀ a, (G a).IsShareProfile (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  have hone : (fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) =
      fun _ ↦ ENNReal.ofFracCode (FracCode.ofNat 1) := by
    funext q
    rw [(hsp q.1).2 q.2, ENNReal.ofFracCode_ofNat, Nat.cast_one]
  refine E.isComputable_chargedLfp hγ hm (fun a ↦ (hsp a).1) hcf hc0 hct hc
    (fun a R ↦ ((hsp a).2 R).le) ?_
  rw [hone]
  exact (ENNReal.isComputable_ofFracCode (Computable.const _)).2

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
