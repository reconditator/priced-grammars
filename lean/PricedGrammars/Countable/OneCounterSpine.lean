/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.OneCounterPattern
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.SpineLaw

/-!
# The spine of a one-counter pattern

At a one-counter pattern (`CountableSkeleton.oneCounter`), a charge positive on every production,
shares of share scale one at every rule and a vector `x` finite and positive at every rule (the
solved charge of a profile among them), the spine is the Doob transform of the mean matrix of the
pricing output by `x` (`CountableSkeleton.spineKernel`). At a *single-shift* pattern every interior
production `p` references rules at one shift `j_p`, so the spine at an interior rule `R_n` chooses
`p` with probability `sp_p`, is killed with probability `γ(p)/Γ̄(p)`, and otherwise moves to level
`n + j_p`. When the *share drift* `Σ_p sp_p·j_p` is at most `0` at every interior rule, the level is
a Lyapunov function of the spine off the finitely many boundary rules, and the Foster–Lyapunov
criterion for killed kernels (`NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov`) kills the spine
almost surely: the harmonic part vanishes, and on a productive pattern at a share profile
homogeneous on the interior the profile is exact.

## Main definitions

* `OneCounterPattern.interiorShift` — the shift `j_p` of an interior production (the largest shift
  of its references; `0` at a terminal production).
* `OneCounterPattern.shareDrift` — the share drift `Σ_p sp_p·j_p` of a profile's interior row at an
  index.

## Main results

* `OneCounterPattern.interiorShift_eq_of_isSingleShift` — at a single-shift pattern every reference
  of `p` lies at shift `j_p`.
* `OneCounterPattern.spineKernel_smul_level` — at a single-shift pattern, a positive charge and `x`
  finite at every rule and nonzero at the interior rule `(n, φ)`: for every function `f` of the
  level, the spine's expectation of `f(level)` after one step from `(n, φ)` is
  `Σ_p sp_p·(1 − γ(p)/Γ̄(p))·f(n + j_p)`.
* `OneCounterPattern.harmonicPart_eq_zero_of_shareDrift_nonpos` — finitely many rules per level, a
  positive charge, shares of share scale one at every rule, a single-shift pattern, share drift at
  most `0` at every interior rule, and `x` finite and positive at every rule: the harmonic part at
  `x` vanishes.
* `OneCounterPattern.isExactProfile_of_shareDrift_nonpos` — finitely many rules per level, a
  productive pattern, a positive charge, a share profile homogeneous on the interior, a single-shift
  pattern and `shareDrift ≤ 0` at every index: the profile is exact (`𝔥 ≡ 0`).
* `OneCounterPattern.interiorDrift_eq_sum_degree_mul_interiorShift`,
  `OneCounterPattern.interiorDrift_eq_shareDrift` — at a single-shift pattern
  `mp′(1) = Σ_p Q(p)·|p|·j_p`; at a degenerate interior it is the share drift of `Q`'s rows.

## Modeling decisions

* **The spine is the library's spine kernel.** The spine is `CountableSkeleton.spineKernel` at `x`;
  its probability of never being killed is `CountableSkeleton.escapeProbability`, and "the spine is
  killed almost surely" is read as `harmonicPart = 0` through
  `CountableSkeleton.escapeProbability_eq_iInf`.
* **The shift of a production.** `interiorShift p` is the largest shift of the references of `p`
  (`0` at a terminal production, whose share then adds `0` to the drift); at a single-shift
  pattern it is the common shift `j_p`.
* **Drift per rule.** `harmonicPart_eq_zero_of_shareDrift_nonpos` reads the drift at every
  interior level separately and assumes no homogeneity; the exactness statement reads it at the
  interior row of a profile homogeneous on the interior, which is the same condition at every
  level. The charge need not be homogeneous.
* **Any finite positive vector.** The vanishing is proved at every `x` finite and positive at every
  rule, not only at the least fixed point: the identity `d_x + M_x x = x` holds there at share
  scale one.

## Scope

* Only one direction: share drift at most `0` gives exactness. No statement is made at positive
  drift (escape), nor at patterns with several shifts in one production.
* Productivity is used only to make the expected charge finite and positive
  (`harmonicPart_eq_zero_of_shareDrift_nonpos` asks only for a vector finite and positive at every
  rule); no exactness statement is made at a pattern that is not productive.
* With one rule per level the level of the spine is a walk; that reading is not a separate
  statement here.

## Tags

one-counter pattern, spine, Doob transform, Foster–Lyapunov criterion, exact profile, drift
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-- **The shift** `j_p` of an interior production: the largest shift of its references (`0` at a
terminal production). At a single-shift pattern every reference of `p` lies at this shift. -/
def interiorShift {φ : Φ} (p : O.InteriorProduction φ) : ℤ :=
  WithBot.unbotD 0 ((O.interiorMult φ p).support.sup fun y => (y.1 : WithBot ℤ))

/-- **The share drift** `Σ_p sp_p·j_p` of the interior row of `sp` at index `φ`. An infinite entry
of the row reads `0`; a share profile and a law have none. -/
def shareDrift (sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ : Φ) : ℝ :=
  ∑ p, (O.interiorRow sp φ p).toReal * O.interiorShift p

variable {O}

/-- At a single-shift pattern every reference of an interior production lies at its shift. -/
theorem interiorShift_eq_of_isSingleShift (hss : O.IsSingleShift) {φ : Φ}
    {p : O.InteriorProduction φ} {y : ℤ × Φ} (hy : O.interiorMult φ p y ≠ 0) :
    O.interiorShift p = y.1 := by
  have hsup : ((O.interiorMult φ p).support.sup fun y => (y.1 : WithBot ℤ)) = y.1 := by
    refine le_antisymm (Finset.sup_le fun y' hy' => ?_)
      (Finset.le_sup (f := fun y => (y.1 : WithBot ℤ)) (Finsupp.mem_support_iff.2 hy))
    exact le_of_eq (congrArg (fun z : ℤ => (z : WithBot ℤ))
      (hss φ p y' y (Finsupp.mem_support_iff.1 hy') hy))
  rw [interiorShift, hsup, WithBot.unbotD_coe]

/-- A terminal interior production has shift `0`. -/
theorem interiorShift_of_mult_eq_zero {φ : Φ} {p : O.InteriorProduction φ}
    (h : O.interiorMult φ p = 0) : O.interiorShift p = 0 := by
  simp [interiorShift, h]

/-- At an interior level `n ≥ n_∂` the level `n + j_p` is nonnegative. -/
theorem le_add_interiorShift {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ) :
    0 ≤ (n : ℤ) + O.interiorShift p := by
  by_cases h : O.interiorMult φ p = 0
  · rw [interiorShift_of_mult_eq_zero h]; omega
  · obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 h
    have hsup : (O.interiorMult φ p).support.sup (fun y => (y.1 : WithBot ℤ)) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := y.1))
        (Finset.le_sup (f := fun y => (y.1 : WithBot ℤ)) (Finsupp.mem_support_iff.2 hy))
    obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.1 hsup
    obtain ⟨y', hy', hy'z⟩ := Finset.exists_mem_eq_sup _
      (⟨y, Finsupp.mem_support_iff.2 hy⟩ : (O.interiorMult φ p).support.Nonempty)
      (fun y => (y.1 : WithBot ℤ))
    have hshift : O.interiorShift p = y'.1 := by
      rw [interiorShift, hy'z, WithBot.unbotD_coe]
    have := O.neg_nBd_le_shift φ p y' (Finsupp.mem_support_iff.1 hy')
    rw [hshift]
    omega

/-- **The spine's level after one step**: at a single-shift pattern, a positive charge and `x`
finite at every rule and nonzero at the interior rule `(n, φ)`, the spine from `(n, φ)` chooses
the interior production `p` with probability `sp_p`, is killed with probability `γ(p)/Γ̄(p)` and
otherwise moves to level `n + j_p`: for every function `f` of the level,
`(𝔎 f(level))(n, φ) = Σ_p sp_p·(1 − γ(p)/Γ̄(p))·f(n + j_p)`. -/
theorem spineKernel_smul_level (hss : O.IsSingleShift)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} (hγ : (oneCounter O).IsPositiveCharge γ)
    (sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞) {x : ℕ × Φ → ℝ≥0∞} (hfin : ∀ S, x S ≠ ⊤)
    {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (hx0 : x (n, φ) ≠ 0) (f : ℕ → ℝ≥0∞) :
    ((oneCounter O).spineKernel γ sp x • fun S => f S.1) (n, φ) =
      ∑ p, sp (n, φ) (O.interiorProd hn p) *
        (1 - (γ (n, φ) (O.interiorProd hn p) : ℝ≥0∞) /
          (oneCounter O).prodCharge γ x (O.interiorProd hn p)) *
        f ((n : ℤ) + O.interiorShift p).toNat := by
  rw [NonnegKernel.smul_apply]
  simp_rw [spineKernel_eq_tsum_shares γ sp hx0 (hfin _), ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  set P := O.interiorProd hn p with hP
  set Γ := (oneCounter O).prodCharge γ x P with hΓ
  change ∑' S, sp (n, φ) P * (((O.interiorMultAt n p S : ℕ) : ℝ≥0∞) * x S / Γ) * f S.1 = _
  have hΓ0 : Γ ≠ 0 := (prodCharge_pos x (hγ _ P)).ne'
  have hΓt : Γ ≠ ⊤ := prodCharge_ne_top γ hfin P
  have hstep : ∀ S, sp (n, φ) P * (((O.interiorMultAt n p S : ℕ) : ℝ≥0∞) * x S / Γ) *
      f S.1 = sp (n, φ) P * Γ⁻¹ *
        ((O.interiorMultAt n p S : ℝ≥0∞) * (x S * f S.1)) := fun S => by
    rw [div_eq_mul_inv]
    ring
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_left]
  rw [tsum_eq_sum (s := (O.interiorMultAt n p).support) (fun S hS => by
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul])]
  rw [O.sum_interiorMultAt hn p (fun S => x S * f S.1)]
  have hlev : ∀ y ∈ (O.interiorMult φ p).support,
      (O.interiorMult φ p y : ℝ≥0∞) * (x (((n : ℤ) + y.1).toNat, y.2) *
        f (((n : ℤ) + y.1).toNat, y.2).1) =
      f ((n : ℤ) + O.interiorShift p).toNat *
        ((O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2)) := fun y hy => by
    rw [interiorShift_eq_of_isSingleShift hss (Finsupp.mem_support_iff.1 hy)]
    ring
  rw [Finset.sum_congr rfl hlev, ← Finset.mul_sum]
  have hsum : ∑ y ∈ (O.interiorMult φ p).support,
      (O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2) =
      Γ - γ (n, φ) P := by
    rw [hΓ, hP, prodCharge, mult_interiorProd, O.sum_interiorMultAt hn p x,
      ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
  rw [hsum]
  have hdiv : (Γ - γ (n, φ) P) * Γ⁻¹ = 1 - (γ (n, φ) P : ℝ≥0∞) / Γ := by
    rw [← div_eq_mul_inv, ENNReal.sub_div (fun _ _ => hΓ0), ENNReal.div_self hΓ0 hΓt]
  calc sp (n, φ) P * Γ⁻¹ * (f ((n : ℤ) + O.interiorShift p).toNat * (Γ - γ (n, φ) P))
      = sp (n, φ) P * ((Γ - γ (n, φ) P) * Γ⁻¹) * f ((n : ℤ) + O.interiorShift p).toNat := by
        ring
    _ = _ := by rw [hdiv]

/-- **Share drift at most `0` at every interior rule gives a vanishing harmonic part**: with
finitely many rules per level, a positive charge, shares of share scale one at every rule, a
single-shift pattern, `Σ_p sp_p·j_p ≤ 0` at every interior rule, and `x` finite and positive at
every rule, the harmonic part at `x` vanishes (the spine is killed almost surely). -/
theorem harmonicPart_eq_zero_of_shareDrift_nonpos [Finite Φ]
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} (hγ : (oneCounter O).IsPositiveCharge γ)
    {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsClosedShareProfile sp) (hss : O.IsSingleShift)
    (hdrift : ∀ n (hn : O.nBd ≤ n) φ,
      ∑ p, (sp (n, φ) (O.interiorProd hn p)).toReal * O.interiorShift p ≤ 0)
    {x : ℕ × Φ → ℝ≥0∞} (hpos : ∀ S, x S ≠ 0) (hfin : ∀ S, x S ≠ ⊤) :
    (oneCounter O).harmonicPart γ sp x = 0 := by
  set K := (oneCounter O).spineKernel γ sp x with hK
  -- row masses and killing
  have hrow : ∀ R, (K • (1 : ℕ × Φ → ℝ≥0∞)) R + (oneCounter O).spineKilling γ sp x R = 1 :=
    fun R => by
      rw [NonnegKernel.smul_apply]
      simp only [Pi.one_apply, mul_one]
      exact tsum_spineKernel_add_spineKilling hγ hsp hfin (hpos R)
  have hkill_pos : ∀ R, (oneCounter O).spineKilling γ sp x R ≠ 0 := fun R => by
    rw [spineKilling_eq_tsum_shares γ sp (hpos R) (hfin R)]
    have hex : ∃ p, sp R p ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := hsp R
      rw [shareScale_apply, tsum_congr h, tsum_zero] at h1
      exact zero_ne_one h1
    obtain ⟨p, hp⟩ := hex
    refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum p)).ne'
    exact ENNReal.mul_pos hp (ENNReal.div_pos (ENNReal.coe_ne_zero.2 (hγ R p).ne')
      (prodCharge_ne_top γ hfin p)).ne'
  have hK1 : K • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1 := fun R => by
    rw [Pi.one_apply, ← hrow R]; exact le_self_add
  have hkill : ∀ R, ∃ k, (K ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1 := fun R => by
    refine ⟨1, ?_⟩
    rw [pow_one, ← hrow R]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (hK1 R)) (hkill_pos R)
  -- the level as a Lyapunov function
  set V : ℕ × Φ → ℝ≥0∞ := fun S => (S.1 : ℝ≥0∞) with hV
  have hVfin : ∀ S, V S ≠ ⊤ := fun S => ENNReal.natCast_ne_top _
  have hlevel_fin : ∀ N : ℕ, {S : ℕ × Φ | S.1 < N}.Finite := fun N =>
    ((Set.finite_Iio N).prod Set.finite_univ).subset fun S hS => ⟨hS, trivial⟩
  have hVsub : ∀ c, c ≠ ⊤ → {S | V S ≤ c}.Finite := fun c hc => by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc
    refine (hlevel_fin N).subset fun S hS => ?_
    change S.1 < N
    have h : ((S.1 : ℕ) : ℝ≥0∞) < N := lt_of_le_of_lt hS hN
    exact_mod_cast h
  have hdriftV : ∀ R ∉ {S : ℕ × Φ | S.1 < O.nBd}, (K • V) R ≤ V R := by
    rintro ⟨n, φ⟩ hR
    have hn : O.nBd ≤ n := not_lt.1 hR
    rw [hK, hV, spineKernel_smul_level hss hγ sp hfin hn (hpos _) (fun k => (k : ℝ≥0∞))]
    have hcast : ∀ p : O.InteriorProduction φ,
        ((((n : ℤ) + O.interiorShift p).toNat : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((n : ℝ) + O.interiorShift p) := fun p => by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      have := le_add_interiorShift hn p
      exact_mod_cast Int.toNat_of_nonneg this
    have hspt : ∀ p : O.InteriorProduction φ, sp (n, φ) (O.interiorProd hn p) ≠ ⊤ := fun p => by
      have h1 := hsp (n, φ)
      rw [shareScale_apply] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ ENNReal.le_tsum _)
    have hsum1 : ∑ p, (sp (n, φ) (O.interiorProd hn p)).toReal = 1 := by
      have h1 := hsp (n, φ)
      rw [shareScale_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype] at h1
      have h1' : ∑ p, sp (n, φ) (O.interiorProd hn p) = 1 := h1
      rw [← ENNReal.toReal_sum (fun p _ => hspt p), h1', ENNReal.toReal_one]
    calc ∑ p, sp (n, φ) (O.interiorProd hn p) *
          (1 - (γ (n, φ) (O.interiorProd hn p) : ℝ≥0∞) /
            (oneCounter O).prodCharge γ x (O.interiorProd hn p)) *
          ((((n : ℤ) + O.interiorShift p).toNat : ℕ) : ℝ≥0∞)
        ≤ ∑ p, sp (n, φ) (O.interiorProd hn p) *
            ENNReal.ofReal ((n : ℝ) + O.interiorShift p) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hcast p]
          calc sp (n, φ) (O.interiorProd hn p) * (1 - _) *
                ENNReal.ofReal ((n : ℝ) + O.interiorShift p)
              ≤ sp (n, φ) (O.interiorProd hn p) * 1 *
                  ENNReal.ofReal ((n : ℝ) + O.interiorShift p) := by
                gcongr; exact tsub_le_self
            _ = _ := by rw [mul_one]
      _ = ENNReal.ofReal (∑ p, (sp (n, φ) (O.interiorProd hn p)).toReal *
            ((n : ℝ) + O.interiorShift p)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
            (by exact_mod_cast le_add_interiorShift hn p)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hspt p)]
      _ ≤ ENNReal.ofReal n := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hd := hdrift n hn φ
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
          linarith
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hF : {S : ℕ × Φ | S.1 < O.nBd}.Finite := hlevel_fin _
  have hzero := NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov hK1 hVfin hVsub hF hdriftV
    hkill
  funext R
  have hesc : (oneCounter O).escapeProbability γ sp x R = 0 := by
    rw [escapeProbability_eq_iInf hpos hfin R]
    have h := congrFun hzero R
    rw [NonnegKernel.harmonicPart_apply] at h
    simpa only [NonnegKernel.smul_apply, Pi.one_apply, Pi.zero_apply, mul_one, hK] using h
  rw [escapeProbability_apply, ENNReal.div_eq_zero_iff] at hesc
  rcases hesc with h | h
  · exact h
  · exact absurd h (hfin R)

/-- **The spine of a one-counter pattern: share drift at most `0` gives an exact profile.** With
finitely many rules per level, on a productive pattern, at a positive charge and a share profile
homogeneous on the interior, if the pattern is single-shift and the share drift
`Σ_p sp_p·j_p` of the interior row is at most `0` at every index, then the harmonic part at the
profile's solved charge vanishes. -/
theorem isExactProfile_of_shareDrift_nonpos [Finite Φ] (hG : (oneCounter O).Productive)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} (hγ : (oneCounter O).IsPositiveCharge γ)
    {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞} (hsp : (oneCounter O).IsShareProfile sp)
    (hhom : O.IsLevelHomogeneous sp) (hss : O.IsSingleShift)
    (hdrift : ∀ φ, O.shareDrift sp φ ≤ 0) : (oneCounter O).IsExactProfile γ sp := by
  have hfin : ∀ S, (oneCounter O).chargedLfp γ sp S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top
      (chargedLfp_le_structuralBound_of_isProductive γ hsp.isUnnormalizedShares
        (hG S)).2.ne
      (chargedLfp_le_structuralBound_of_isProductive γ hsp.isUnnormalizedShares
        (hG S)).1
  have hpos : ∀ S, (oneCounter O).chargedLfp γ sp S ≠ 0 := fun S => by
    refine ((chargedLfp_pos_iff γ sp S).2 ?_).ne'
    have : Fintype ((oneCounter O).Production S) := Fintype.ofFinite _
    rw [tsum_fintype]
    refine ENNReal.sum_ne_top.2 fun p _ => ENNReal.div_ne_top
      (hsp.isUnnormalizedShares S p).2 (prodCharge_pos _ (hγ S p)).ne'
  refine harmonicPart_eq_zero_of_shareDrift_nonpos hγ hsp.isClosedShareProfile hss
    (fun n hn φ => ?_) hpos hfin
  have h := hdrift φ
  rw [shareDrift] at h
  simpa only [hhom n hn φ] using h

/-- **The interior drift at a single-shift pattern**: `mp′(1) = Σ_p Q(p)·|p|·j_p`, `|p|` the number
of references and `j_p` the shift of `p`. -/
theorem interiorDrift_eq_sum_degree_mul_interiorShift (hss : O.IsSingleShift)
    (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ : Φ) :
    O.interiorDrift Q φ = ∑ p, (O.interiorRow Q φ p).toReal *
      ((O.interiorMult φ p).degree * O.interiorShift p) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [interiorShift_eq_of_isSingleShift hss (Finsupp.mem_support_iff.1 hy)]

/-- **At a degenerate interior the interior drift is the share drift** of the same rows:
`mp′(1) = Σ_p Q(p)·j_p`. -/
theorem interiorDrift_eq_shareDrift (hdeg : O.IsDegenerateInterior)
    (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ : Φ) :
    O.interiorDrift Q φ = O.shareDrift Q φ := by
  have hss : O.IsSingleShift := by
    intro φ p y y' hy hy'
    obtain ⟨a, ha⟩ := (Finsupp.sum_eq_one_iff _).1 (hdeg φ p)
    rw [ha, Finsupp.single_apply_ne_zero] at hy hy'
    rw [hy.1, hy'.1]
  rw [interiorDrift_eq_sum_degree_mul_interiorShift hss, shareDrift]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := hdeg φ p
  simp [this]

end OneCounterPattern

end PricedGrammars

end
