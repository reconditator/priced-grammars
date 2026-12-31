/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.Pricing.SizeTiltLimitExistence
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.FinishingLawDecidable
import PricedGrammars.StructureChange.ConstrainedForgetBijection

/-!
# The limit at the wall of the size tilt's share vectors, at proper rows with productive support

`SizeTiltLimitExistence` states the existence of the limit at strictly positive rows. Here entries
of the rows `Q` may vanish: they are nonnegative and proper (every row sums to one), and the support
skeleton `G.maskSub hQ.support` (the productions of positive value) is productive, which a proper
law that finishes (every rule derives a finite tree with probability one) gives. The statement is
derived from the positive case by transporting every object along the support skeleton.

## Main results

* `Skeleton.sizeTransform_maskSub` — the size transform of rows vanishing off a kept set `K` is
  the size transform on `G.maskSub K` of the restricted rows.
* `Skeleton.sizeTiltRows_eq_maskExtend`, `Skeleton.tiltWall_maskSub` — the size-tilt rows are the
  restricted size-tilt rows extended by zero, and the walls agree.
* `Skeleton.chartInv_maskExtend` — the read-off on `G` of a law supported on `K` is the read-off on
  `G.maskSub K` extended by zero and rescaled by `n_R / maskDeg K R`.
* `Skeleton.exists_tendsto_chartInv_sizeTiltRows_of_support` — the limit of the read-off shares at
  proper nonnegative rows with productive support skeleton and `ρ ≤ 1`, at a positive charge.
* `Skeleton.exists_tendsto_chartInv_sizeTiltRows_of_finishing` — the limit of the read-off shares at
  proper rows whose size transform at one is one (the law finishes), at a positive charge.

## Modeling decisions

* "Proper" here means `IsProperLaw` (rows sum to one); zero entries are allowed. Finishing
  (`sizeTransform Q 1 R = 1` at every rule) is a hypothesis of the `_of_finishing` form only.
* The limit at the support is read from `exists_tendsto_chartInv_sizeTiltRows` on the support
  skeleton.
* The skeleton `G` is any finite skeleton; productivity of `G` is not assumed, only of the support
  skeleton, and the finishing form assumes neither.

## Scope

Rows whose support skeleton is not productive are not treated by the support form.
`exists_tendsto_chartInv_sizeTiltRows_of_finishing` derives the two hypotheses of the support form
(productive support, `ρ ≤ 1`) from finishing.

## Tags

size tilt, share vector, wall, support skeleton
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Transport

variable (K : G.KeptSet)

/-- The rows of `G` read at the kept productions: a function on the productions of `G.maskSub K`. -/
def maskReadRows (Q : G.ProdFun) : (G.maskSub K).ProdFun := fun R p => Q R p.1

/-- Reading a derivation of a kept subgraph in the skeleton keeps its node count, for rule types in
any universe. -/
theorem nodeCount_eq_of_maskForget :
    ∀ {R : V} (τ : (G.maskSub K).Derivation R) {σ : G.Derivation R},
      G.maskForget K τ = some σ → DerivationLaw.nodeCount τ = DerivationLaw.nodeCount σ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro σ hσ
    simp only [maskForget] at hσ
    split_ifs at hσ with hs
    cases hσ
    rw [DerivationLaw.nodeCount_node_sum, DerivationLaw.nodeCount_node_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ =>
      ih S k (Option.some_get _).symm

/-- **The size transform sees only the support**: for rows vanishing off the kept set `K`, the size
transform on `G` is the size transform on `G.maskSub K` of the restricted rows. -/
theorem sizeTransform_maskSub {Q : G.ProdFun} (hA : ∀ R p, p ∉ K R → Q R p = 0) (z : ℝ) (R : V) :
    BranchingGap.sizeTransform G Q z R =
      BranchingGap.sizeTransform (G.maskSub K) (maskReadRows K Q) z R := by
  classical
  unfold BranchingGap.sizeTransform
  choose g hg using fun t : (G.maskSub K).Derivation R =>
    exists_maskForget_eq_some K t
  have hginj : Function.Injective g := fun t₁ t₂ h =>
    maskForget_injective K t₁ t₂ (hg t₁) (h ▸ (hg t₂))
  set f : G.Derivation R → ℝ≥0∞ := fun τ =>
    ENNReal.ofReal z ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob Q) with hf
  have hterm : ∀ t : (G.maskSub K).Derivation R,
      ENNReal.ofReal z ^ DerivationLaw.nodeCount t * ENNReal.ofReal (t.prob (maskReadRows K Q))
        = f (g t) := by
    intro t
    rw [hf]
    simp only
    rw [← nodeCount_eq_of_maskForget K t (hg t)]
    rw [show t.prob (maskReadRows K Q) = (g t).prob Q from
      prob_restrict_of_maskForget Q K t (hg t)]
  rw [tsum_congr hterm]
  refine (hginj.tsum_eq fun τ hτ => ?_).symm
  have hpos : τ.prob Q ≠ 0 := by
    intro h0
    apply hτ
    simp [h0]
  have huses : ∀ u ∈ τ.uses, u.2 ∈ K u.1 := by
    intro u hu
    by_contra hnot
    apply hpos
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨u, hu, hA u.1 u.2 hnot⟩)
  obtain ⟨t, ht⟩ := exists_maskForget_eq_of_uses K τ huses
  exact ⟨t, Option.some_injective _ ((hg t).symm.trans ht)⟩

/-- **The size-tilt rows of a law supported on `K`** are the size-tilt rows of the restricted law on
`G.maskSub K`, extended by zero. -/
theorem sizeTiltRows_eq_maskExtend {Q : G.ProdFun} (hA : ∀ R p, p ∉ K R → Q R p = 0) (z : ℝ) :
    G.sizeTiltRows Q z = G.maskExtend K ((G.maskSub K).sizeTiltRows (maskReadRows K Q) z) := by
  funext R p
  by_cases h : p ∈ K R
  · rw [G.maskExtend_of_mem K _ h, sizeTiltRows_apply]
    refine Eq.trans ?_
      (sizeTiltRows_apply (G := G.maskSub K) (maskReadRows K Q) z R ⟨p, h⟩).symm
    simp only [sizeTransform_maskSub K hA]
    rfl
  · rw [G.maskExtend_of_notMem K _ h, sizeTiltRows_apply, hA R p h]
    simp

/-- **The walls agree**: the wall of the size tilt of a law supported on `K` is the wall of the
restricted law on `G.maskSub K`. -/
theorem tiltWall_maskSub {Q : G.ProdFun} (hA : ∀ R p, p ∉ K R → Q R p = 0) :
    G.tiltWall Q = (G.maskSub K).tiltWall (maskReadRows K Q) := by
  unfold tiltWall sizeWall
  refine iInf_congr fun R => ?_
  simp only [sizeTransform_maskSub K hA]

/-- **The read-off on `G` of a law extended by zero from `G.maskSub K`** is the read-off on
`G.maskSub K` at the inherited charge, extended by zero and rescaled by `n_R / maskDeg K R`. -/
theorem chartInv_maskExtend [DecidableEq V] (γ : G.ProdFun) (W : (G.maskSub K).ProdFun) (R : V)
    (p : G.Production R) :
    G.chartInv γ (G.maskExtend K W) R p =
      ((G.n R : ℝ) / (G.maskDeg K R : ℝ)) *
        G.maskExtend K ((G.maskSub K).chartInv (G.maskCharge γ K) W) R p := by
  by_cases h : p ∈ K R
  · have hd : (G.maskDeg K R : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 (K.nonempty (R := R))).ne'
    obtain ⟨q, hq⟩ : ∃ q : (G.maskSub K).Production R, q.1 = p := ⟨⟨p, h⟩, rfl⟩
    subst hq
    have e1 : G.maskExtend K W R q.1 = W R q := G.maskExtend_of_mem K W q.2
    have e2 : G.maskExtend K ((G.maskSub K).chartInv (G.maskCharge γ K) W) R q.1 =
        (G.maskSub K).chartInv (G.maskCharge γ K) W R q :=
      G.maskExtend_of_mem K ((G.maskSub K).chartInv (G.maskCharge γ K) W) q.2
    have e3 : (G.maskSub K).chartInv (G.maskCharge γ K) W R q =
        (G.maskDeg K R : ℝ) * W R q * (γ R q.1 + ∑ S, (G.mult R q.1 S : ℝ) *
          (G.maskSub K).expectedCharge (G.maskCharge γ K) W S) /
          (G.maskSub K).expectedCharge (G.maskCharge γ K) W R := by
      rw [chartInv_apply, maskSub_n]
      rfl
    rw [chartInv_apply, e1, e2, e3, prodChargeAtExpected_apply]
    simp only [expectedCharge_maskExtend]
    field_simp
  · rw [G.maskExtend_of_notMem K _ h, chartInv_apply, G.maskExtend_of_notMem K _ h]
    simp

/-- **The size-tilt read-off at a kept production** is the restricted read-off, rescaled by
`n_R / maskDeg K R`. Here the rows `Q` vanish off the kept set `K`. -/
theorem chartInv_sizeTiltRows_of_mem [DecidableEq V] {Q : G.ProdFun}
    (hA : ∀ R p, p ∉ K R → Q R p = 0) (γ : G.ProdFun) (x : ℝ) {R : V}
    (q : (G.maskSub K).Production R) :
    G.chartInv γ (G.sizeTiltRows Q x) R q.1 =
      ((G.n R : ℝ) / (G.maskDeg K R : ℝ)) *
        (G.maskSub K).chartInv (G.maskCharge γ K) ((G.maskSub K).sizeTiltRows (maskReadRows K Q) x)
          R q := by
  rw [sizeTiltRows_eq_maskExtend K hA x, chartInv_maskExtend,
    G.maskExtend_of_mem K _ q.2]
  rfl

/-- **The size-tilt read-off at a removed production** is zero. Here the rows `Q` vanish off the
kept set `K`. -/
theorem chartInv_sizeTiltRows_of_notMem [DecidableEq V] {Q : G.ProdFun}
    (hA : ∀ R p, p ∉ K R → Q R p = 0) (γ : G.ProdFun) (x : ℝ) {R : V} {p : G.Production R}
    (h : p ∉ K R) : G.chartInv γ (G.sizeTiltRows Q x) R p = 0 := by
  rw [sizeTiltRows_eq_maskExtend K hA x, chartInv_maskExtend, G.maskExtend_of_notMem K _ h,
    mul_zero]

end Transport

section Support

variable {γ Q : G.ProdFun}

/-- A production outside the support of a proper law has value zero. -/
theorem eq_zero_of_notMem_support (hQ : G.IsProperLaw Q) :
    ∀ R (p : G.Production R), p ∉ hQ.support R → Q R p = 0 := fun R p h =>
  le_antisymm (not_lt.1 fun hp => h ((G.mem_supportMask Q p).2 hp)) (hQ.1 R p)

/-- A proper law is the extension by zero of its restriction to its support. -/
theorem eq_maskExtend_support (hQ : G.IsProperLaw Q) :
    Q = G.maskExtend hQ.support (maskReadRows hQ.support Q) := by
  funext R p
  by_cases h : p ∈ hQ.support R
  · rw [G.maskExtend_of_mem _ _ h]; rfl
  · rw [G.maskExtend_of_notMem _ _ h]; exact eq_zero_of_notMem_support hQ R p h

/-- The restriction of a proper law to its support is a proper law of the support skeleton. -/
theorem isProperLaw_maskReadRows_support (hQ : G.IsProperLaw Q) :
    (G.maskSub hQ.support).IsProperLaw (maskReadRows hQ.support Q) := by
  refine ⟨fun R p => hQ.1 R p.1, fun R => ?_⟩
  have h := G.sum_maskExtend_mul hQ.support (maskReadRows hQ.support Q) R fun _ => 1
  simp only [mul_one] at h
  rw [← h, ← eq_maskExtend_support hQ]
  exact hQ.2 R

/-- The restriction of a proper law to its support is strictly positive. -/
theorem isPositiveLaw_maskReadRows_support (hQ : G.IsProperLaw Q) :
    (G.maskSub hQ.support).IsPositiveLaw (maskReadRows hQ.support Q) :=
  fun _ p => (G.mem_supportMask Q p.1).1 p.2

/-- The mean matrix of a proper law is the mean matrix of its restriction to the support. -/
theorem meanMatrix_eq_maskReadRows_support (hQ : G.IsProperLaw Q) :
    G.meanMatrix Q = (G.maskSub hQ.support).meanMatrix (maskReadRows hQ.support Q) := by
  have h := G.meanMatrix_maskExtend hQ.support (maskReadRows hQ.support Q)
  rw [← eq_maskExtend_support hQ] at h
  exact h

/-- **The limits transport**: if the read-off shares of the restricted size tilt on the support
skeleton converge, so do those on `G`, at every production. Here `Q` is proper. -/
theorem exists_tendsto_of_support [DecidableEq V] {R : V} {p : G.Production R}
    (hQ : G.IsProperLaw Q) {F : Filter ℝ} {u : ℝ → ℝ}
    (hu : ∀ x, G.chartInv γ (G.sizeTiltRows Q x) R p = u x)
    (hlim : ∀ q : (G.maskSub hQ.support).Production R, q.1 = p →
      ∃ L, Tendsto
        (fun x => (G.maskSub hQ.support).chartInv (G.maskCharge γ hQ.support)
          ((G.maskSub hQ.support).sizeTiltRows (maskReadRows hQ.support Q) x) R q) F (𝓝 L)) :
    ∃ L, Tendsto u F (𝓝 L) := by
  by_cases h : p ∈ hQ.support R
  · obtain ⟨L, hL⟩ := hlim ⟨p, h⟩ rfl
    refine ⟨((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ)) * L, ?_⟩
    have := hL.const_mul ((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ))
    refine this.congr fun x => ?_
    rw [← hu x]
    exact (chartInv_sizeTiltRows_of_mem hQ.support (eq_zero_of_notMem_support hQ) γ x ⟨p, h⟩).symm
  · refine ⟨0, tendsto_const_nhds.congr fun x => ?_⟩
    rw [← hu x]
    exact (chartInv_sizeTiltRows_of_notMem hQ.support (eq_zero_of_notMem_support hQ) γ x h).symm

end Support

/-- **The size-tilt limit at proper rows with zeros.**  On any finite skeleton, at proper
nonnegative rows
`Q` whose support skeleton `G.maskSub hQ.support` is productive and whose mean matrix has spectral
radius at most one, and a positive charge `γ`, the read-off share
`chartInv γ (sizeTiltRows Q x) R p` has a limit as `x` tends to the wall `x* = tiltWall Q` from
below, and as `x → ∞` when `x* = ∞`.  No hypothesis on the critical components, and no
positivity of `Q`. -/
theorem exists_tendsto_chartInv_sizeTiltRows_of_support [DecidableEq V] {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hprod : (G.maskSub hQ.support).Productive) (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V)
    (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hA := eq_zero_of_notMem_support hQ
  have hwall := tiltWall_maskSub hQ.support hA
  have hρ' : ((G.maskSub hQ.support).meanMatrix (maskReadRows hQ.support Q)).realRadius ≤ 1 := by
    rw [← meanMatrix_eq_maskReadRows_support hQ]; exact hρ
  have main := fun q => exists_tendsto_chartInv_sizeTiltRows (G := G.maskSub hQ.support) hprod
    (isPositiveCharge_maskCharge G γ hγ hQ.support) (isProperLaw_maskReadRows_support hQ)
    (isPositiveLaw_maskReadRows_support hQ) hρ' R q
  refine ⟨fun w hw => ?_, fun hw => ?_⟩
  · exact exists_tendsto_of_support hQ (fun _ => rfl) fun q _ => (main q).1 w (hwall ▸ hw)
  · exact exists_tendsto_of_support hQ (fun _ => rfl) fun q _ => (main q).2 (hwall ▸ hw)

/-- **The limit of the read-off shares, at proper rows that finish.** On any finite skeleton, at
proper rows `Q` (zero entries allowed) that finish, that is, every rule derives a finite tree with
probability one (`sizeTransform G Q 1 R = 1`), and a positive charge `γ`, the read-off share
`chartInv γ (sizeTiltRows Q x) R p` has a limit as `x` tends to the wall `x* = tiltWall Q` from
below, and as `x → ∞` when `x* = ∞`. The support skeleton is then productive and the mean matrix has
spectral radius at most one (both derived). -/
theorem exists_tendsto_chartInv_sizeTiltRows_of_finishing [DecidableEq V] {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, BranchingGap.sizeTransform G Q 1 R = 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hQ' := isProperLaw_maskReadRows_support hQ
  have hpos' := isPositiveLaw_maskReadRows_support hQ
  have hext : ∀ T, (G.maskSub hQ.support).extinctionVector (maskReadRows hQ.support Q) T = 1 :=
    fun T => by
      have h1 := hfin T
      rw [sizeTransform_maskSub hQ.support (eq_zero_of_notMem_support hQ),
        BranchingGap.sizeTransform_one,
        tsum_ofReal_prob_eq_ofReal_extinctionVector hQ'] at h1
      exact ENNReal.ofReal_eq_one.1 h1
  obtain ⟨hprod, hρ'⟩ := (forall_extinctionVector_eq_one_iff_productive hQ' hpos').1 hext
  refine exists_tendsto_chartInv_sizeTiltRows_of_support hγ hQ hprod ?_ R p
  rw [meanMatrix_eq_maskReadRows_support hQ]; exact hρ'



end Skeleton

end PricedGrammars

end
