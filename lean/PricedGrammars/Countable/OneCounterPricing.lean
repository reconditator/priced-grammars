/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LeastDerivationSize
public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.LevelFunctionBound

/-!
# One-counter patterns: the pricing

On a one-counter pattern (`CountableSkeleton.oneCounter`) with a share-homogeneous profile and
charge, the charged operator at an interior rule reads a window of levels around it through one
function of its index within the level: the expected charge `Γ̄_sp` solves a nonlinear recurrence of
finite order in the levels, with the boundary equations below `n_∂`, and it is the least solution.
With an interior terminal production at every index the pricing is bounded and the finite picture
holds (on a productive pattern, at a share profile and a positive charge): `Γ̄_n ≤ γ(e)/sp_e`, the
`ℓ∞` spectral radius of the priced mean matrix is below one, the harmonic part vanishes and the
depth tails are geometric. With no interior terminal production, under the same hypotheses, the
expected charge grows at least linearly in the level, some interior production references only lower
levels, and the share series `shr` of its index has a root in `[1, ∞)`.

A first section proves, on every countable skeleton, that a bounded-charge profile under a charge
floor has geometric depth tails.

## Main definitions

* `OneCounterPattern.interiorPricingStep` — the recurrence
  `u ↦ (Σ_p sp_p/(γ_p + Σ_{(j,ψ)} c_p(j, ψ)·u(j, ψ)))⁻¹` of an index, on a window `u` of values at
  relative levels.

## Main results

* `OneCounterPattern.chargedPhiAtShares_oneCounter_eq_interiorPricingStep` — at a
  share-homogeneous profile and charge the charged operator at `(n, φ)`, `n ≥ n_∂`, is its index's
  recurrence read on the levels around `n`.
* `OneCounterPattern.chargedPhiAtShares_oneCounter_congr` — at an interior rule the charged operator
  reads only the levels `n − j_dn, …, n + j_up` (any charge and shares; finitely many rules per
  level).
* `OneCounterPattern.isLeast_chargedLfp_oneCounter` — at a share-homogeneous profile and charge,
  `Γ̄_sp` is the least solution of the recurrence at the interior levels and the pricing equations
  at the boundary levels.
* `OneCounterPattern.oneCounter_pricing_recurrence` — the three together.
* `OneCounterPattern.chargedLfp_oneCounter_le_of_isTerminal` — at a share profile with a charge,
  share-homogeneous with the profile, an interior terminal production `e` at index `φ` gives
  `Γ̄(n, φ) ≤ γ(e)/sp_e` at every interior level.
* `OneCounterPattern.hasChargeFloor_oneCounter` — a positive level-homogeneous charge has a charge
  floor (finitely many rules per level).
* `OneCounterPattern.mem_boundedChargeProfiles_oneCounter` — productive, finitely many rules per
  level, an interior terminal production at every index: a share profile share-homogeneous with its
  charge is of bounded charge.
* `OneCounterPattern.oneCounter_pricing_of_interior_terminal` — the finite picture: the terminal
  bound, bounded charge, `ρ_∞ < 1`, `𝔥 = 0`, geometric depth tails; productive, positive charge, a
  share profile share-homogeneous with it, finitely many rules per level, an interior terminal
  production at every index.
* `OneCounterPattern.leastCharge_mul_div_downShift_le_chargedLfp` — with no interior terminal
  production, `Γ̄(n, φ) ≥ γ_min·(n + 1 − n_∂)/j_dn` at shares of share scale at most one, any charge
  (`x/0 = ∞` for `x ≠ 0` and `0/0 = 0` when `j_dn = 0`).
* `OneCounterPattern.iSup_chargedLfp_oneCounter_eq_top` — and so `Γ̄` is unbounded under
  a charge floor.
* `OneCounterPattern.exists_interiorMult_shift_neg` — with no interior terminal production and a
  productive interior rule, some interior production has all its shifts negative.
* `OneCounterPattern.exists_shareHarmonic_eq_one` — at a share profile, if the index has no
  interior terminal production and a production with all shifts negative, its share series has a
  root in `[1, ∞)`.
* `OneCounterPattern.oneCounter_pricing_of_no_interior_terminal` — the four together; productive,
  share profile, positive level-homogeneous charge, finitely many and at least one rule per level.

## Modeling decisions

* **Homogeneity where the recurrence needs it.** The recurrence and its least-solution form read the
  interior rows of the charge and the profile at level `n_∂`, so they assume share-homogeneity. The
  finite-order window, the linear lower bound and the descending production assume none; the
  terminal bound assumes a share-homogeneous charge and profile.
* **Rules per level.** Every statement allows several rules per level. The bounded case asks for an
  interior terminal production at EVERY index (with one rule per level: one interior terminal
  production), and the descending production and the root of `shr` are at some index.
* **Depth tails** are stated through `CountableSkeleton.heightMass` of the pricing output at the
  least fixed point, the mass of the derivations of height at most `n`.
* **Constants in `[0, ∞]`.** `γ_min` is `CountableSkeleton.leastCharge`, `sup Γ̄` the supremum in
  `[0, ∞]`; the lower bound is written `γ_min·(n + 1 − n_∂)/j_dn` with truncated subtraction and
  `ENNReal` division.

## Scope

* The recurrence is stated as an identity of the charged operator and a least-solution property; no
  algorithm and no computability statement for `Γ̄_n` is made here.
* Productivity cannot be dropped from the bounded case (a rule that is not productive has `Γ̄ = ∞`
  under a charge floor and share scale at most one,
  `CountableSkeleton.eq_top_of_isSupersolution_of_not_isProductive`), nor from the descending
  production and the root of `shr` (the pattern `R_0 → a`, `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩` has neither:
  `OneCounterPattern.OneCounterWitness.climb_witness`).
* The finite picture assumes a terminal production at every index; a pattern with interior terminal
  productions at some indices only is covered by neither of the two cases here.
* The asymptotics of `Γ̄_n` (its exponential rate, the limit of the priced rows) are not stated.

## Tags

one-counter pattern, harmonic mean, least fixed point, recurrence, bounded charge, depth tail
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

universe u v

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-- **The pricing recurrence of an index**: at interior charges `γ` and shares `sp`, a window `u` of
values at relative levels (`u(j, ψ)` the value at shift `j`, index `ψ`) is priced at
`(Σ_p sp_p/(γ_p + Σ_{(j,ψ)} c_p(j, ψ)·u(j, ψ)))⁻¹` over the interior productions of `φ`. -/
def interiorPricingStep (γ : ∀ φ, O.InteriorProduction φ → ℝ≥0)
    (sp : ∀ φ, O.InteriorProduction φ → ℝ≥0∞) (φ : Φ) (u : ℤ × Φ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ p, sp φ p / ((γ φ p : ℝ≥0∞) +
    ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ≥0∞) * u y))⁻¹

variable {O}

/-- The production charge, at a state `x`, of an interior production at level `n ≥ n_∂`, read at
relative levels. -/
theorem prodCharge_interiorProd (γ : ∀ R, (oneCounter O).Production R → ℝ≥0) (x : ℕ × Φ → ℝ≥0∞)
    {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ) :
    (oneCounter O).prodCharge γ x (O.interiorProd hn p) =
      γ (n, φ) (O.interiorProd hn p) + ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2) := by
  rw [prodCharge, mult_interiorProd, O.sum_interiorMultAt hn p x]

/-- The charged operator at an interior rule, as a sum over the interior list. -/
theorem chargedPhiAtShares_oneCounter_interior (γ : ∀ R, (oneCounter O).Production R → ℝ≥0)
    (sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (x : ℕ × Φ → ℝ≥0∞) {n : ℕ}
    (hn : O.nBd ≤ n) (φ : Φ) :
    (oneCounter O).chargedPhiAtShares γ sp x (n, φ) =
      (∑ p, sp (n, φ) (O.interiorProd hn p) / (γ (n, φ) (O.interiorProd hn p) +
        ∑ y ∈ (O.interiorMult φ p).support,
          (O.interiorMult φ p y : ℝ≥0∞) * x (((n : ℤ) + y.1).toNat, y.2)))⁻¹ := by
  rw [chargedPhiAtShares_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype]
  exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [← prodCharge_interiorProd γ x hn p]; rfl)

/-- **The pricing recurrence** (share-homogeneous profile and charge): at every interior rule
`(n, φ)`, `n ≥ n_∂`, the charged operator is its index's recurrence read on the values of `x` at the
levels around `n`. -/
theorem chargedPhiAtShares_oneCounter_eq_interiorPricingStep
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsh : O.IsShareHomogeneous γ sp) (x : ℕ × Φ → ℝ≥0∞) {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) :
    (oneCounter O).chargedPhiAtShares γ sp x (n, φ) =
      O.interiorPricingStep (O.interiorRow γ) (O.interiorRow sp) φ
        (fun y => x (((n : ℤ) + y.1).toNat, y.2)) := by
  rw [chargedPhiAtShares_oneCounter_interior γ sp x hn φ, interiorPricingStep]
  simp only [hsh.1 n hn φ, hsh.2 n hn φ]

/-- **Finite order**: at an interior rule `(n, φ)` the charged operator reads only the levels from
`n − j_dn` to `n + j_up`; any charge and shares. -/
theorem chargedPhiAtShares_oneCounter_congr [Fintype Φ]
    (γ : ∀ R, (oneCounter O).Production R → ℝ≥0) (sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞)
    {x x' : ℕ × Φ → ℝ≥0∞} {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ)
    (hxx : ∀ m ψ, n ≤ m + O.downShift → m ≤ n + O.upShift → x (m, ψ) = x' (m, ψ)) :
    (oneCounter O).chargedPhiAtShares γ sp x (n, φ) =
      (oneCounter O).chargedPhiAtShares γ sp x' (n, φ) := by
  rw [chargedPhiAtShares_oneCounter_interior γ sp x hn φ,
    chargedPhiAtShares_oneCounter_interior γ sp x' hn φ]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun y hy => ?_))
  have hy' := Finsupp.mem_support_iff.mp hy
  have h1 := O.toNat_add_shift hn hy'
  have h2 := O.neg_downShift_le hy'
  have h3 := O.le_upShift hy'
  rw [hxx _ _ (by omega) (by omega)]

/-- **The least fixed point of the charged operator is the least solution** of the recurrence at the
interior levels and the pricing equations at the boundary levels (share-homogeneous profile and
charge). -/
theorem isLeast_chargedLfp_oneCounter
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsh : O.IsShareHomogeneous γ sp) :
    IsLeast {x : ℕ × Φ → ℝ≥0∞ |
        (∀ n φ, O.nBd ≤ n → x (n, φ) = O.interiorPricingStep (O.interiorRow γ)
          (O.interiorRow sp) φ (fun y => x (((n : ℤ) + y.1).toNat, y.2))) ∧
        (∀ n φ, n < O.nBd → x (n, φ) = (oneCounter O).chargedPhiAtShares γ sp x (n, φ))}
      ((oneCounter O).chargedLfp γ sp) := by
  have hset : {x : ℕ × Φ → ℝ≥0∞ |
        (∀ n φ, O.nBd ≤ n → x (n, φ) = O.interiorPricingStep (O.interiorRow γ)
          (O.interiorRow sp) φ (fun y => x (((n : ℤ) + y.1).toNat, y.2))) ∧
        (∀ n φ, n < O.nBd → x (n, φ) = (oneCounter O).chargedPhiAtShares γ sp x (n, φ))} =
      Function.fixedPoints ((oneCounter O).chargedPhiAtShares γ sp) := by
    ext x
    simp only [Set.mem_ofPred_eq, Function.mem_fixedPoints, Function.IsFixedPt]
    constructor
    · rintro ⟨hi, hb⟩
      funext ⟨n, φ⟩
      by_cases h : n < O.nBd
      · exact (hb n φ h).symm
      · rw [chargedPhiAtShares_oneCounter_eq_interiorPricingStep hsh x (not_lt.mp h)]
        exact (hi n φ (not_lt.mp h)).symm
    · intro hx
      refine ⟨fun n φ hn => ?_, fun n φ _ => (congrFun hx (n, φ)).symm⟩
      rw [← chargedPhiAtShares_oneCounter_eq_interiorPricingStep hsh x hn]
      exact (congrFun hx (n, φ)).symm
  rw [hset]
  exact OrderHom.isLeast_lfp _

/-- **The pricing of a one-counter pattern is a recurrence of finite order** (share-homogeneous
profile and charge, finitely many rules per level): at every interior rule the charged operator is
its index's recurrence on the levels around it, it reads only the levels `n − j_dn, …, n + j_up`,
and `Γ̄_sp` is the least solution of the recurrence with the boundary equations. -/
theorem oneCounter_pricing_recurrence [Fintype Φ]
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsh : O.IsShareHomogeneous γ sp) :
    (∀ (x : ℕ × Φ → ℝ≥0∞) n φ, O.nBd ≤ n → (oneCounter O).chargedPhiAtShares γ sp x (n, φ) =
      O.interiorPricingStep (O.interiorRow γ) (O.interiorRow sp) φ
        (fun y => x (((n : ℤ) + y.1).toNat, y.2))) ∧
    (∀ (x x' : ℕ × Φ → ℝ≥0∞) n φ, O.nBd ≤ n →
      (∀ m ψ, n ≤ m + O.downShift → m ≤ n + O.upShift → x (m, ψ) = x' (m, ψ)) →
      (oneCounter O).chargedPhiAtShares γ sp x (n, φ) =
        (oneCounter O).chargedPhiAtShares γ sp x' (n, φ)) ∧
    IsLeast {x : ℕ × Φ → ℝ≥0∞ |
        (∀ n φ, O.nBd ≤ n → x (n, φ) = O.interiorPricingStep (O.interiorRow γ)
          (O.interiorRow sp) φ (fun y => x (((n : ℤ) + y.1).toNat, y.2))) ∧
        (∀ n φ, n < O.nBd → x (n, φ) = (oneCounter O).chargedPhiAtShares γ sp x (n, φ))}
      ((oneCounter O).chargedLfp γ sp) :=
  ⟨fun x _ φ hn => chargedPhiAtShares_oneCounter_eq_interiorPricingStep hsh x hn φ,
    fun _ _ _ φ hn hxx => chargedPhiAtShares_oneCounter_congr γ sp hn φ hxx,
    isLeast_chargedLfp_oneCounter hsh⟩

/-! ### An interior terminal production: the finite picture -/

/-- An interior production with an empty reference multiset is terminal at every interior
level. -/
theorem isTerminal_interiorProd {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} {e : O.InteriorProduction φ}
    (he : O.interiorMult φ e = 0) : (oneCounter O).IsTerminal (O.interiorProd hn e) := by
  ext S
  change O.interiorMultAt n e S = 0
  simp [he]

/-- **The terminal bound**: at a share profile with a share-homogeneous charge and profile, an
interior terminal production `e` at index `φ` gives `Γ̄(n, φ) ≤ γ(e)/sp_e` at every interior
level `n ≥ n_∂`. -/
theorem chargedLfp_oneCounter_le_of_isTerminal
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsShareProfile sp) (hsh : O.IsShareHomogeneous γ sp) {φ : Φ}
    {e : O.InteriorProduction φ} (he : O.interiorMult φ e = 0) {n : ℕ} (hn : O.nBd ≤ n) :
    (oneCounter O).chargedLfp γ sp (n, φ) ≤
      ((O.interiorRow γ φ e : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ e := by
  have := chargedLfp_le_div_of_isTerminal (γ := γ) hsp (isTerminal_interiorProd hn he)
  rwa [hsh.1 n hn φ e, hsh.2 n hn φ e] at this

/-- **A positive level-homogeneous charge has a charge floor** (finitely many rules per level): it
takes finitely many values, all positive. -/
theorem hasChargeFloor_oneCounter [Finite Φ] {γ : ∀ R, (oneCounter O).Production R → ℝ≥0}
    (hγ : (oneCounter O).IsPositiveCharge γ) (hh : O.IsLevelHomogeneous γ) :
    (oneCounter O).HasChargeFloor γ := by
  let T := (Σ k : Fin O.nBd × Φ, (oneCounter O).Production (k.1.val, k.2)) ⊕
    (Σ φ, O.InteriorProduction φ)
  let g : T → ℝ≥0 := Sum.elim (fun t => γ _ t.2) (fun t => O.interiorRow γ t.1 t.2)
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨1, one_pos, fun R _ => ?_⟩
    exact (hT.false (Sum.inr ⟨R.2, Classical.arbitrary _⟩)).elim
  obtain ⟨t₀, ht₀⟩ := Finite.exists_min g
  refine ⟨g t₀, ?_, fun ⟨n, φ⟩ p => ?_⟩
  · rcases t₀ with ⟨k, p⟩ | ⟨φ, p⟩
    · exact hγ _ p
    · exact hγ _ (O.interiorProd le_rfl p)
  · by_cases h : n < O.nBd
    · exact ht₀ (Sum.inl ⟨(⟨n, h⟩, φ), p⟩)
    · have hn := not_lt.mp h
      obtain ⟨q, rfl⟩ := (O.interiorEquiv hn φ).surjective p
      rw [interiorEquiv_apply, hh n hn φ q]
      exact ht₀ (Sum.inr ⟨φ, q⟩)

/-- **Bounded charge with an interior terminal production at every index**: on a productive pattern
with finitely many rules per level, a share profile that is share-homogeneous with its charge is of
bounded charge when every index has an interior terminal production. -/
theorem mem_boundedChargeProfiles_oneCounter [Finite Φ] (hG : (oneCounter O).Productive)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsShareProfile sp) (hsh : O.IsShareHomogeneous γ sp)
    (hterm : ∀ φ, ∃ e : O.InteriorProduction φ, O.interiorMult φ e = 0) :
    sp ∈ (oneCounter O).boundedChargeProfiles γ := by
  have := Fintype.ofFinite Φ
  choose e he using hterm
  set Γ := (oneCounter O).chargedLfp γ sp
  have hint : ∀ φ, ((O.interiorRow γ φ (e φ) : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ (e φ) ≠ ⊤ :=
    fun φ =>
    ENNReal.div_ne_top ENNReal.coe_ne_top (hsp.1 _ (O.interiorProd le_rfl (e φ))).1.ne'
  have hbd : ∀ k : Fin O.nBd × Φ, Γ (k.1.val, k.2) ≠ ⊤ := fun k =>
    ((chargedLfp_le_structuralBound_of_isProductive γ hsp.1 (hG _)).1.trans_lt
      (chargedLfp_le_structuralBound_of_isProductive γ hsp.1 (hG _)).2).ne
  refine mem_boundedChargeProfiles_iff.mpr ⟨hsp, (Finset.univ.sup fun φ =>
    (((O.interiorRow γ φ (e φ) : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ (e φ)).toNNReal) ⊔
      (Finset.univ.sup fun k : Fin O.nBd × Φ => (Γ (k.1.val, k.2)).toNNReal), ?_⟩
  rintro ⟨n, φ⟩
  by_cases h : n < O.nBd
  · have hk := hbd (⟨n, h⟩, φ)
    calc Γ (n, φ) = ((Γ (n, φ)).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hk).symm
      _ ≤ _ := ENNReal.coe_le_coe.mpr (le_sup_of_le_right (Finset.le_sup
          (f := fun k : Fin O.nBd × Φ => (Γ (k.1.val, k.2)).toNNReal)
          (Finset.mem_univ (⟨n, h⟩, φ))))
  · calc Γ (n, φ) ≤ ((O.interiorRow γ φ (e φ) : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ (e φ) :=
          chargedLfp_oneCounter_le_of_isTerminal hsp hsh (he φ) (not_lt.mp h)
      _ = ((((O.interiorRow γ φ (e φ) : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ (e φ)).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal (hint φ)).symm
      _ ≤ _ := ENNReal.coe_le_coe.mpr (le_sup_of_le_left (Finset.le_sup
          (f := fun φ =>
            (((O.interiorRow γ φ (e φ) : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ (e φ)).toNNReal)
          (Finset.mem_univ φ)))

/-- **An interior terminal production at every index: the finite picture.** On a productive
one-counter pattern with finitely many rules per level, at a share profile with a positive charge,
share-homogeneous with the profile, when every index has an interior terminal production: every
interior terminal production `e` bounds `Γ̄(n, φ) ≤ γ(e)/sp_e` at every interior level; the pricing
is bounded; the `ℓ∞` spectral radius of the priced mean matrix is below one; the harmonic part
vanishes; and the depth tails of the pricing output decay geometrically. -/
theorem oneCounter_pricing_of_interior_terminal [Finite Φ] (hG : (oneCounter O).Productive)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsShareProfile sp) (hsh : O.IsShareHomogeneous γ sp)
    (hγ : (oneCounter O).IsPositiveCharge γ)
    (hterm : ∀ φ, ∃ e : O.InteriorProduction φ, O.interiorMult φ e = 0) :
    (∀ φ (e : O.InteriorProduction φ), O.interiorMult φ e = 0 → ∀ n, O.nBd ≤ n →
      (oneCounter O).chargedLfp γ sp (n, φ) ≤
        ((O.interiorRow γ φ e : ℝ≥0) : ℝ≥0∞) / O.interiorRow sp φ e) ∧
    sp ∈ (oneCounter O).boundedChargeProfiles γ ∧
    ((oneCounter O).meanMatrix ((oneCounter O).pricingOutput γ sp
      ((oneCounter O).chargedLfp γ sp))).linftySpectralRadius < 1 ∧
    (oneCounter O).harmonicPart γ sp ((oneCounter O).chargedLfp γ sp) = 0 ∧
    ∃ r C : ℝ≥0∞, r < 1 ∧ C ≠ ⊤ ∧ ∀ k R, 1 - (oneCounter O).heightMass
      ((oneCounter O).pricingOutput γ sp ((oneCounter O).chargedLfp γ sp)) k R ≤
        r ^ k * C := by
  have hfl := hasChargeFloor_oneCounter hγ hsh.1
  have hm := mem_boundedChargeProfiles_oneCounter hG hsp hsh hterm
  have hg0 : (oneCounter O).leastCharge γ ≠ 0 :=
    (((oneCounter O).hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  refine ⟨fun φ e he n hn => chargedLfp_oneCounter_le_of_isTerminal hsp hsh he hn, hm,
    linftySpectralRadius_meanMatrix_lt_one_of_mem_boundedChargeProfiles hfl hm,
    harmonicPart_eq_zero_of_mem_boundedChargeProfiles hfl hm,
    1 - (oneCounter O).leastCharge γ / ⨆ S, (oneCounter O).chargedLfp γ sp S,
    (⨆ S, (oneCounter O).chargedLfp γ sp S) / (oneCounter O).leastCharge γ, ?_, ?_,
    fun k R => ?_⟩
  · exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.div_pos hg0 hm.2.ne).ne'
  · exact ENNReal.div_ne_top hm.2.ne hg0
  · rw [← mul_div_assoc]
    exact one_sub_heightMass_pricingOutput_le_of_mem_boundedChargeProfiles hfl hm k R

/-! ### No interior terminal production: linear growth, a descending production, a root -/

/-- With no interior terminal production every interior production references some rule, at a
level at least `n − j_dn`. -/
theorem exists_mult_interiorProd_ne_zero [Fintype Φ]
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0) {n : ℕ} (hn : O.nBd ≤ n)
    {φ : Φ} (p : O.InteriorProduction φ) :
    ∃ S : ℕ × Φ, (oneCounter O).mult (n, φ) (O.interiorProd hn p) S ≠ 0 ∧
      n ≤ S.1 + O.downShift := by
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr (hnt φ p)
  have hy' := Finsupp.mem_support_iff.mp hy
  have h1 := O.toNat_add_shift hn hy'
  have h2 := O.neg_downShift_le hy'
  refine ⟨(((n : ℤ) + y.1).toNat, y.2), ?_, by omega⟩
  rw [mult_interiorProd_apply]
  convert hy' using 2
  simp only [h1, add_sub_cancel_left]

/-- With no interior terminal production and `j_dn = 0` no interior rule has a derivation. -/
theorem leastDerivationSize_oneCounter_eq_top [Fintype Φ]
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0) (hd : O.downShift = 0)
    {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) : (oneCounter O).leastDerivationSize (n, φ) = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun K => ?_
  have := le_leastDerivationSize_of_forall_exists_mult (G := oneCounter O)
    (h := fun R => if O.nBd ≤ R.1 then K else 0) ?_ (n, φ)
  · simp only [hn, if_true] at this
    exact (by exact_mod_cast Nat.le_succ K : (K : ℕ∞) ≤ (K + 1 : ℕ)).trans this
  rintro ⟨m, ψ⟩ p hpos
  have hm : O.nBd ≤ m := by
    by_contra h
    simp [h] at hpos
  obtain ⟨q, rfl⟩ := (O.interiorEquiv hm ψ).surjective p
  obtain ⟨S, hS, hle⟩ := O.exists_mult_interiorProd_ne_zero hnt hm q
  refine ⟨S, hS, ?_⟩
  have : O.nBd ≤ S.1 := by omega
  simp [hm, this]

/-- **Linear growth with no interior terminal production**: at shares of share scale at most one and
any charge, `Γ̄(n, φ) ≥ γ_min·(n + 1 − n_∂)/j_dn` at every rule (in `[0, ∞]`, where `x/0 = ∞` for
`x ≠ 0` and `0/0 = 0` when `j_dn = 0`). -/
theorem leastCharge_mul_div_downShift_le_chargedLfp [Fintype Φ]
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0)
    {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsc : ∀ R, (oneCounter O).shareScale sp R ≤ 1)
    (γ : ∀ R, (oneCounter O).Production R → ℝ≥0) (n : ℕ) (φ : Φ) :
    (oneCounter O).leastCharge γ * ((n + 1 - O.nBd : ℕ) : ℝ≥0∞) / O.downShift ≤
      (oneCounter O).chargedLfp γ sp (n, φ) := by
  have hsup : (oneCounter O).IsSupersolution γ sp ((oneCounter O).chargedLfp γ sp) :=
    ((oneCounter O).chargedPhiAtShares_chargedLfp γ sp).le
  have hL := leastCharge_mul_leastDerivationSize_le hsc hsup (n, φ)
  set g := (oneCounter O).leastCharge γ
  set d := O.downShift
  set a := n + 1 - O.nBd
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha]
      simp
    have hn : O.nBd ≤ n := by omega
    rw [leastDerivationSize_oneCounter_eq_top hnt hd hn φ] at hL
    rcases eq_or_ne g 0 with hg | hg
    · simp [hg]
    · simp only [ENat.toENNReal_top, ENNReal.mul_top hg, top_le_iff] at hL
      rw [hL]
      exact le_top
  -- `j_dn ≥ 1`: the level function `⌊(m + 1 − n_∂)/j_dn⌋`
  have hlev := le_leastDerivationSize_of_forall_exists_mult (G := oneCounter O)
    (h := fun R => (R.1 + 1 - O.nBd) / d) ?_ (n, φ)
  · refine le_trans ?_ hL
    rw [mul_div_assoc]
    gcongr
    refine le_trans ?_ (by exact_mod_cast hlev : (((a / d + 1 : ℕ) : ℕ∞) : ℝ≥0∞) ≤ _)
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hd.ne')) (Or.inl (by simp))]
    have : a < (a / d + 1) * d := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hd
    simp only [ENat.toENNReal_coe]
    exact_mod_cast this.le
  rintro ⟨m, ψ⟩ p hpos
  have hm : O.nBd ≤ m := by
    by_contra h
    have : m + 1 - O.nBd = 0 := by omega
    simp [this] at hpos
  obtain ⟨q, rfl⟩ := (O.interiorEquiv hm ψ).surjective p
  obtain ⟨S, hS, hle⟩ := O.exists_mult_interiorProd_ne_zero hnt hm q
  refine ⟨S, hS, ?_⟩
  have hge : d ≤ m + 1 - O.nBd := by
    by_contra h
    simp [Nat.div_eq_of_lt (not_le.mp h)] at hpos
  calc (m + 1 - O.nBd) / d = (m + 1 - O.nBd - d + d) / d := by rw [Nat.sub_add_cancel hge]
    _ = (m + 1 - O.nBd - d) / d + 1 := Nat.add_div_right _ hd
    _ ≤ (S.1 + 1 - O.nBd) / d + 1 := by
        have hdd : d = O.downShift := rfl
        exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

/-- **Unbounded pricing with no interior terminal production**: under a charge floor, at shares
of share scale at most one, `sup Γ̄ = ∞` (finitely many rules per level, at least one). -/
theorem iSup_chargedLfp_oneCounter_eq_top [Finite Φ] [Nonempty Φ]
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0)
    {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsc : ∀ R, (oneCounter O).shareScale sp R ≤ 1)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} (hfl : (oneCounter O).HasChargeFloor γ) :
    ⨆ R, (oneCounter O).chargedLfp γ sp R = ⊤ := by
  have := Fintype.ofFinite Φ
  have hg0 : (oneCounter O).leastCharge γ ≠ 0 :=
    (((oneCounter O).hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  obtain ⟨R₀⟩ := (oneCounter O).nonempty (0, Classical.arbitrary Φ)
  have hgt : (oneCounter O).leastCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ _ R₀)
  by_contra hC
  set C := ⨆ R, (oneCounter O).chargedLfp γ sp R
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_ne_top (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top O.downShift)) hg0)
  have h := (leastCharge_mul_div_downShift_le_chargedLfp hnt hsc γ (O.nBd + K)
    (Classical.arbitrary Φ)).trans (le_iSup (fun R => (oneCounter O).chargedLfp γ sp R)
      (O.nBd + K, Classical.arbitrary Φ))
  have ha : O.nBd + K + 1 - O.nBd = K + 1 := by omega
  rw [ha] at h
  rcases Nat.eq_zero_or_pos O.downShift with hd | hd
  · rw [hd, Nat.cast_zero, ENNReal.div_zero (mul_ne_zero hg0 (by simp))] at h
    exact hC (top_le_iff.mp h)
  have h' : ((K + 1 : ℕ) : ℝ≥0∞) ≤ C * O.downShift / (oneCounter O).leastCharge γ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl hgt), mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hd.ne')) (Or.inl (by simp))).mp h
  exact absurd (hK.trans_le ((by exact_mod_cast Nat.le_succ K : (K : ℝ≥0∞) ≤ (K + 1 : ℕ)).trans
    h')) (lt_irrefl _)

/-- **A descending interior production**: with no interior terminal production and some productive
interior rule, some interior production has a reference and all its references at negative shifts.
-/
theorem exists_interiorMult_shift_neg
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0)
    (hprod : ∃ n φ, O.nBd ≤ n ∧ (oneCounter O).IsProductive (n, φ)) :
    ∃ (φ : Φ) (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0 ∧
      ∀ y, O.interiorMult φ p y ≠ 0 → y.1 < 0 := by
  classical
  have hP : ∃ d n φ, O.nBd ≤ n ∧ (oneCounter O).IsProductive (n, φ) ∧
      (oneCounter O).depth (n, φ) = d := by
    obtain ⟨n, φ, hn, hp⟩ := hprod
    exact ⟨_, n, φ, hn, hp, rfl⟩
  obtain ⟨n, φ, hn, hp, hd⟩ := Nat.find_spec hP
  set w := (oneCounter O).witnessProduction hp
  obtain ⟨q, hq⟩ := (O.interiorEquiv hn φ).surjective w
  refine ⟨φ, q, hnt φ q, fun y hy => ?_⟩
  have h1 := O.toNat_add_shift hn hy
  have hS : (oneCounter O).mult (n, φ) w (((n : ℤ) + y.1).toNat, y.2) ≠ 0 := by
    rw [← hq, interiorEquiv_apply, mult_interiorProd_apply]
    convert hy using 2
    simp only [h1, add_sub_cancel_left]
  obtain ⟨hSp, hSd⟩ := (oneCounter O).witnessProduction_spec hp hS
  by_contra hneg
  have hlev : O.nBd ≤ (((n : ℤ) + y.1).toNat) := by omega
  exact Nat.find_min hP (hd ▸ hSd) ⟨_, _, hlev, hSp, rfl⟩

/-- **The share series has a root in `[1, ∞)`**: at a share profile, if no interior production of
the index `φ` is terminal and one of them has all its references at negative shifts, then
`shr(𝔷) = 1` for some `𝔷 ≥ 1` (`shr(1) ≤ 1`, and `shr` is continuous and unbounded on
`[1, ∞)`). -/
theorem exists_shareHarmonic_eq_one {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsShareProfile sp) {φ : Φ}
    (hnt : ∀ p : O.InteriorProduction φ, O.interiorMult φ p ≠ 0) {p₀ : O.InteriorProduction φ}
    (hneg : ∀ y, O.interiorMult φ p₀ y ≠ 0 → y.1 < 0) :
    ∃ z, 1 ≤ z ∧ O.shareHarmonic sp φ z = 1 := by
  have hfin : ∀ p : O.InteriorProduction φ, O.interiorRow sp φ p ≠ ⊤ :=
    fun p => (hsp.1 _ (O.interiorProd le_rfl p)).2
  have hsum : ∑ p, (O.interiorRow sp φ p).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun p _ => hfin p]
    have := hsp.2 (O.nBd, φ)
    rw [shareScale, ← (O.interiorEquiv le_rfl φ).tsum_eq, tsum_fintype] at this
    have h' : ∑ p, O.interiorRow sp φ p = 1 := this
    rw [h', ENNReal.toReal_one]
  -- `shr(1) ≤ 1`
  have h1 : O.shareHarmonic sp φ 1 ≤ 1 := by
    unfold shareHarmonic
    refine (Finset.sum_le_sum fun p _ => ?_).trans hsum.le
    rw [shiftPolynomial_one]
    have : (1 : ℝ) ≤ (O.interiorMult φ p).degree := by
      have := (Finsupp.degree_eq_zero_iff (O.interiorMult φ p)).not.mpr (hnt p)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    exact div_le_self ENNReal.toReal_nonneg this
  -- a point `Z ≥ 1` with `shr(Z) ≥ 1`
  set s₀ := (O.interiorRow sp φ p₀).toReal
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ((O.interiorMult φ p₀).degree : ℝ) := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := ENNReal.toReal_pos (hsp.1 _ (O.interiorProd le_rfl p₀)).1.ne' (hfin p₀)
  have hb : 0 < b := by
    have := (Finsupp.degree_eq_zero_iff (O.interiorMult φ p₀)).not.mpr (hnt p₀)
    rw [hbdef]
    exact_mod_cast Nat.pos_of_ne_zero this
  set Z := max 1 (b / s₀)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hshp : O.shiftPolynomial p₀ Z ≤ b * Z⁻¹ := by
    rw [shiftPolynomial, hbdef, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hZ (by have := hneg y (Finsupp.mem_support_iff.mp hy); omega)
  have hpos₀ := O.shiftPolynomial_pos (hnt p₀) hZ0
  have h2 : 1 ≤ O.shareHarmonic sp φ Z := by
    have hterm : 1 ≤ s₀ / O.shiftPolynomial p₀ Z := by
      rw [le_div_iff₀ hpos₀, one_mul]
      refine hshp.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ hZ0]
      have := le_max_right 1 (b / s₀)
      rw [div_le_iff₀ hs₀] at this
      linarith [mul_comm s₀ Z]
    refine hterm.trans ?_
    exact Finset.single_le_sum (f := fun p => (O.interiorRow sp φ p).toReal /
      O.shiftPolynomial p Z) (fun p _ => div_nonneg ENNReal.toReal_nonneg
        (O.shiftPolynomial_nonneg p hZ0)) (Finset.mem_univ p₀)
  have hcont : ContinuousOn (O.shareHarmonic sp φ) (Set.Icc 1 Z) :=
    (O.continuousOn_shareHarmonic sp hnt).mono fun z hz => zero_lt_one.trans_le hz.1
  obtain ⟨z, hz, hz1⟩ := intermediate_value_Icc hZ hcont ⟨h1, h2⟩
  exact ⟨z, hz.1, hz1⟩

/-- **No interior terminal production: the pricing is unbounded.** On a productive one-counter
pattern with finitely many rules per level (at least one), at a share profile and a positive
level-homogeneous charge, when no interior production is terminal: `Γ̄(n, φ) ≥
γ_min·(n + 1 − n_∂)/j_dn` at every rule, so `sup Γ̄ = ∞`; some interior production at some index
`φ` has a reference and all its shifts negative; and the share series of `φ` has a root in
`[1, ∞)`. -/
theorem oneCounter_pricing_of_no_interior_terminal [Fintype Φ] [Nonempty Φ]
    (hG : (oneCounter O).Productive) {γ : ∀ R, (oneCounter O).Production R → ℝ≥0}
    {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞} (hsp : (oneCounter O).IsShareProfile sp)
    (hγ : (oneCounter O).IsPositiveCharge γ) (hh : O.IsLevelHomogeneous γ)
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0) :
    (∀ n φ, (oneCounter O).leastCharge γ * ((n + 1 - O.nBd : ℕ) : ℝ≥0∞) / O.downShift ≤
      (oneCounter O).chargedLfp γ sp (n, φ)) ∧
    ⨆ R, (oneCounter O).chargedLfp γ sp R = ⊤ ∧
    ∃ (φ : Φ) (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0 ∧
      (∀ y, O.interiorMult φ p y ≠ 0 → y.1 < 0) ∧ ∃ z, 1 ≤ z ∧ O.shareHarmonic sp φ z = 1 := by
  have hsc : ∀ R, (oneCounter O).shareScale sp R ≤ 1 := fun R => (hsp.2 R).le
  obtain ⟨φ, p, hp, hneg⟩ := exists_interiorMult_shift_neg hnt
    ⟨O.nBd, Classical.arbitrary Φ, le_rfl, hG _⟩
  exact ⟨leastCharge_mul_div_downShift_le_chargedLfp hnt hsc γ,
    iSup_chargedLfp_oneCounter_eq_top hnt hsc (hasChargeFloor_oneCounter hγ hh),
    φ, p, hp, hneg, exists_shareHarmonic_eq_one hsp (hnt φ) hneg⟩

end OneCounterPattern

end PricedGrammars

end
