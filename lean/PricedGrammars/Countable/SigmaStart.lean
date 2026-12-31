/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DisjointUnionSkeleton
import PricedGrammars.Classical.Order.FixedPointSemiconj

/-!
# A fresh start over a countable skeleton, and the union of countably many summands

A *fresh start* over a countable skeleton `G` adds one rule, `none`, whose productions are indexed
by a countable nonempty type `ι`, the production `i` referencing the rule `target i` once and
nothing else. The *union with a fresh start* of a countable family of countable skeletons `G j`
with starts `s j` is the fresh start over their disjoint union aimed at the starts: the start
`s_⊔ → ⟨s_j⟩`, one production per summand. No old production references the fresh start, so the
pricing of every summand is unchanged and only the start is solved again: the least fixed point at
the start is the share-weighted harmonic mean of the production charges `Γ̄^⊔_j = γ°_j + Γ̄_j(s_j)`
of its productions.

## Main definitions

* `CountableSkeleton.addStart` — the fresh start over a countable skeleton.
* `CountableSkeleton.addStartRows` — a row function on it: `f₀` at the fresh productions, `f`
  elsewhere (charges, shares).
* `CountableSkeleton.sigmaStart` — the union with a fresh start of a countable family.
* `CountableSkeleton.sigmaStartRows` — a row function on the union assembled from the summands'
  and the start row's.
* `CountableSkeleton.startProdCharge` — `Γ̄^⊔_j = γ°_j + Γ̄_j(s_j)`.

## Main results

* `CountableSkeleton.chargedLfp_addStart_some`,
  `CountableSkeleton.chargedLfp_addStart_none` — the least fixed point of the fresh start
  is that of `G` at every old rule; at the fresh start it is the harmonic mean of
  `γ°_i + Γ̄(target i)`; any charge, any shares.
* `CountableSkeleton.chargedLfp_sigmaStart_some`,
  `CountableSkeleton.chargedLfp_sigmaStart_none` — on the union every summand keeps its
  least fixed point and the start's is the harmonic mean of the `Γ̄^⊔_j`.
* `CountableSkeleton.sigmaStart_exists_startShares_iff` — at mixture weights `ν` (positive,
  summing to one) a start row of shares (positive, finite, summing to one) whose pricing output is
  `ν` exists iff `Σ_j ν_j Γ̄^⊔_j < ∞`; the start charges are positive.
* `CountableSkeleton.sigmaStart_startShares_eq_of_pricingOutput` — such a start row is
  `ν_j Γ̄^⊔_j / Σ_i ν_i Γ̄^⊔_i`, and the start's least fixed point is `Σ_i ν_i Γ̄^⊔_i`.
* `CountableSkeleton.sigmaStart_mixture` — the two statements together.

## Modeling decisions

* **Rules `Option V`.** The fresh start is `none`; the old rule `R` is `some R`. The fresh
  productions live in the universe of `G`'s productions, so the index type `ι` does too.
* **Row functions assembled, not edited.** A charge or a share vector on the fresh start is the
  pair (old rows, fresh row); on the union it is the summands' rows with the start row. Nothing is
  read from a law: the start row realising mixture weights is solved for in shares.
* **Mixture weights in the open simplex.** The weights are positive (a share profile has positive
  shares) and sum to one; the summands' expected charges `Γ̄_j(s_j)` may be infinite (then no start
  rule's shares realise the weights, and the sum is infinite).

## Scope

Nothing is said about the derivations or the law of the union (the mixture of the summands' laws
with one root prepended), nor about weights with a zero entry. The summands' shares and charges are
arbitrary: the statements read only their least fixed points at the starts.

## Tags

countable skeleton, fresh start, disjoint union, model average, mixture weights, harmonic mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u w

section AddStart

variable {V : Type u} (G : CountableSkeleton.{u, w} V) {ι : Type w} [Countable ι] [Nonempty ι]

/-- **The fresh start** over a countable skeleton: the rule `none` with one production `i` per
index, referencing `target i` once; every old rule keeps its productions, with references read in
`Option V`. -/
abbrev addStart (target : ι → V) : CountableSkeleton (Option V) where
  Production x := @Option.rec V (fun _ => Type w) ι G.Production x
  countable
    | none => inferInstanceAs (Countable ι)
    | some R => G.countable R
  nonempty
    | none => inferInstanceAs (Nonempty ι)
    | some R => G.nonempty R
  mult
    | none, i => Finsupp.single (some (target i)) 1
    | some R, p => (G.mult R p).embDomain Function.Embedding.some

/-- **A row function on the fresh start**: `f₀ i` at the fresh production `i`, `f` at the old
productions. -/
def addStartRows {α : Type*} (target : ι → V) (f : ∀ R, G.Production R → α) (f₀ : ι → α) :
    ∀ x, (G.addStart target).Production x → α
  | none, i => f₀ i
  | some R, p => f R p

variable {G} (target : ι → V)

/-- On the fresh start over `G`, an old production references the old rule `S` as in `G`. -/
theorem addStart_mult_some_some (R : V) (p : G.Production R) (S : V) :
    (G.addStart target).mult (some R) p (some S) = G.mult R p S :=
  Finsupp.embDomain_apply_self _ _ S

/-- An old production does not reference the fresh start. -/
theorem addStart_mult_some_none (R : V) (p : G.Production R) :
    (G.addStart target).mult (some R) p none = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨_, h⟩ => Option.some_ne_none _ h

open Classical in
/-- On the fresh start over `G`, the fresh production `i` references `target i` once and nothing
else. -/
theorem addStart_mult_none (i : ι) (x : Option V) :
    (G.addStart target).mult none i x = if some (target i) = x then 1 else 0 :=
  Finsupp.single_apply

/-- On the fresh start over `G`, the production charge of an old production is that of `G` at the
restricted vector. -/
theorem addStart_prodCharge_some (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (x : Option V → ℝ≥0∞) (R : V) (p : G.Production R) :
    (G.addStart target).prodCharge γ x (R := some R) p =
      G.prodCharge (fun S => γ (some S)) (fun S => x (some S)) p := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, ← (Option.some_injective V).tsum_eq]
  · exact congrArg _ (tsum_congr fun S =>
      congrArg (fun n : ℕ => (n : ℝ≥0∞) * x (some S)) (addStart_mult_some_some target R p S))
  · intro y hy
    cases y with
    | none => simp at hy
    | some S => exact ⟨S, rfl⟩

/-- On the fresh start over `G`, the production charge of the fresh production `i` is
`γ°_i + x(target i)`. -/
theorem addStart_prodCharge_none (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (x : Option V → ℝ≥0∞) (i : ι) :
    (G.addStart target).prodCharge γ x (R := none) i = γ none i + x (some (target i)) := by
  classical
  rw [prodCharge_eq_tsum, tsum_eq_single (some (target i)) fun y hy => by
    rw [addStart_mult_none, if_neg (Ne.symm hy), Nat.cast_zero, zero_mul]]
  rw [addStart_mult_none, if_pos rfl, Nat.cast_one, one_mul]

/-- On the fresh start over `G`, the charged operator at an old rule is that of `G` at the
restricted vector. -/
theorem addStart_chargedPhiAtShares_some (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) (x : Option V → ℝ≥0∞) (R : V) :
    (G.addStart target).chargedPhiAtShares γ m x (some R) =
      G.chargedPhiAtShares (fun S => γ (some S)) (fun S => m (some S)) (fun S => x (some S))
        R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  exact congrArg _ (tsum_congr fun p => by rw [addStart_prodCharge_some])

/-- The charged operator at the fresh start: the share-weighted harmonic mean of `γ°_i + x(target
i)`.
-/
theorem addStart_chargedPhiAtShares_none (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) (x : Option V → ℝ≥0∞) :
    (G.addStart target).chargedPhiAtShares γ m x none =
      (∑' i : ι, m none i / (γ none i + x (some (target i))))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  exact congrArg _ (tsum_congr fun i => by rw [addStart_prodCharge_none])

/-- **The least fixed point of the fresh start at an old rule** is that of `G`; any charge, any
shares. -/
theorem chargedLfp_addStart_some (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) (R : V) :
    (G.addStart target).chargedLfp γ m (some R) =
      G.chargedLfp (fun S => γ (some S)) (fun S => m (some S)) R :=
  (congrFun (OrderHom.lfp_eq_comp_of_semiconj some fun x =>
    funext fun S => (addStart_chargedPhiAtShares_some target γ m x S).symm) R).symm

/-- **The least fixed point of the fresh start at the start** is the share-weighted harmonic mean
of `γ°_i + Γ̄(target i)`, `Γ̄` the least fixed point of `G`; any charge, any shares. -/
theorem chargedLfp_addStart_none (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) :
    (G.addStart target).chargedLfp γ m none =
      (∑' i : ι, m none i / (γ none i + G.chargedLfp (fun S => γ (some S))
        (fun S => m (some S)) (target i)))⁻¹ := by
  rw [chargedLfp, ← OrderHom.map_lfp, ← chargedLfp,
    addStart_chargedPhiAtShares_none]
  simp only [chargedLfp_addStart_some]

end AddStart

section SigmaStart

variable {ι : Type w} [Countable ι] [Nonempty ι] {V : ι → Type u}

/-- **The union with a fresh start** of a countable family of countable skeletons `G j` with
starts `s j`: the disjoint union with the start `s_⊔ → ⟨s_j⟩`, one production per summand. -/
abbrev sigmaStart (G : ∀ j, CountableSkeleton.{u, w} (V j)) (s : ∀ j, V j) :
    CountableSkeleton (Option (Σ j, V j)) :=
  (sigma G).addStart fun j => ⟨j, s j⟩

/-- **A row function on the union** assembled from the summands' rows `f j` and the start row
`f₀`. -/
def sigmaStartRows {α : Type*} (G : ∀ j, CountableSkeleton.{u, w} (V j)) (s : ∀ j, V j)
    (f : ∀ j R, (G j).Production R → α) (f₀ : ι → α) :
    ∀ x, (sigmaStart G s).Production x → α :=
  (sigma G).addStartRows (fun j => ⟨j, s j⟩) (fun R => f R.1 R.2) f₀

variable {G : ∀ j, CountableSkeleton.{u, w} (V j)} {s : ∀ j, V j}

/-- **The production charge of the start production of the summand `j`**:
`Γ̄^⊔_j = γ°_j + Γ̄_j(s_j)`, with `γ°_j` the start charge and `Γ̄_j(s_j)` the least fixed point of
the summand at its start. -/
def startProdCharge (G : ∀ j, CountableSkeleton.{u, w} (V j)) (s : ∀ j, V j)
    (γ : ∀ j R, (G j).Production R → ℝ≥0) (m : ∀ j R, (G j).Production R → ℝ≥0∞)
    (γ₀ : ι → ℝ≥0) (j : ι) : ℝ≥0∞ :=
  γ₀ j + (G j).chargedLfp (γ j) (m j) (s j)

/-- **Every summand keeps its least fixed point in the union**; any charges, any shares. -/
theorem chargedLfp_sigmaStart_some (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) (γ₀ : ι → ℝ≥0) (m₀ : ι → ℝ≥0∞) (j : ι) (R : V j) :
    (sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
      (some ⟨j, R⟩) = (G j).chargedLfp (γ j) (m j) R := by
  rw [chargedLfp_addStart_some]
  exact sigma_chargedLfp (G := G) (fun R => γ R.1 R.2) (fun R => m R.1 R.2) j R

/-- **The start's least fixed point in the union** is the share-weighted harmonic mean
`(Σ_j m₀_j / Γ̄^⊔_j)⁻¹`; any charges, any shares. -/
theorem chargedLfp_sigmaStart_none (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) (γ₀ : ι → ℝ≥0) (m₀ : ι → ℝ≥0∞) :
    (sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
      none = (∑' j, m₀ j / startProdCharge G s γ m γ₀ j)⁻¹ := by
  rw [chargedLfp, ← OrderHom.map_lfp, ← chargedLfp,
    addStart_chargedPhiAtShares_none]
  refine congrArg _ (tsum_congr fun j => ?_)
  rw [chargedLfp_addStart_some]
  exact congrArg (fun t => m₀ j / ((γ₀ j : ℝ≥0∞) + t))
    (sigma_chargedLfp (G := G) (fun R => γ R.1 R.2) (fun R => m R.1 R.2) j (s j))

/-- The pricing output of the union at the start production of the summand `j`:
`m₀_j · Γ̄(s_⊔) / Γ̄^⊔_j`. -/
theorem sigmaStart_pricingOutput_none (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) (γ₀ : ι → ℝ≥0) (m₀ : ι → ℝ≥0∞) (j : ι) :
    (sigmaStart G s).pricingOutput (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
      ((sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀)
        (sigmaStartRows G s m m₀)) none j =
      m₀ j * (∑' i, m₀ i / startProdCharge G s γ m γ₀ i)⁻¹ /
        startProdCharge G s γ m γ₀ j := by
  rw [pricingOutput, chargedLfp_sigmaStart_none, addStart_prodCharge_none,
    chargedLfp_sigmaStart_some]
  rfl

omit [Countable ι] in
/-- The start row of shares solved from its pricing output: if a start row `sp` summing to one
prices the positive weights `ν` (summing to one) against positive `a`, then `Σ ν a` is finite,
equals the harmonic mean of `a` at `sp`, and `sp_j = ν_j a_j / Σ ν a`. -/
theorem startRow_eq_of_pricingOutput {a ν sp : ι → ℝ≥0∞} (ha : ∀ j, 0 < a j)
    (hν : ∀ j, 0 < ν j) (hν1 : ∑' j, ν j = 1) (hsp1 : ∑' j, sp j = 1)
    (h : ∀ j, sp j * (∑' i, sp i / a i)⁻¹ / a j = ν j) :
    (∑' j, ν j * a j) ≠ ⊤ ∧ (∑' i, sp i / a i)⁻¹ = ∑' j, ν j * a j ∧
      ∀ j, sp j = ν j * a j / ∑' i, ν i * a i := by
  set H := ∑' i, sp i / a i
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hν_le : ∀ j, ν j ≤ 1 := fun j => hν1 ▸ ENNReal.le_tsum j
  have haT : ∀ j, a j ≠ ⊤ := by
    intro j hj
    have := h j
    rw [hj, ENNReal.div_top] at this
    exact (hν j).ne this
  have hHinv : H⁻¹ ≠ ⊤ := by
    intro hH'
    have hspj : sp j₀ ≠ 0 := by
      intro h0
      have := h j₀
      rw [h0, zero_mul, ENNReal.zero_div] at this
      exact (hν j₀).ne this
    have := h j₀
    rw [hH', ENNReal.mul_top hspj, ENNReal.top_div_of_ne_top (haT j₀)] at this
    exact absurd (this ▸ hν_le j₀) (by simp)
  have hHinv0 : H⁻¹ ≠ 0 := by
    intro h0
    have := h j₀
    rw [h0, mul_zero, ENNReal.zero_div] at this
    exact (hν j₀).ne this
  have hnu : ∀ j, ν j * a j = sp j * H⁻¹ := fun j => by
    rw [← h j, ENNReal.div_mul_cancel (ha j).ne' (haT j)]
  have hT : ∑' j, ν j * a j = H⁻¹ := by
    simp_rw [hnu, ENNReal.tsum_mul_right, hsp1, one_mul]
  refine ⟨hT ▸ hHinv, hT.symm, fun j => ?_⟩
  rw [hT, hnu, ENNReal.mul_div_cancel_right hHinv0 hHinv]

omit [Countable ι] in
/-- The start row `ν_j a_j / Σ ν a` prices the positive weights `ν` (summing to one) against
positive `a` when `Σ ν a` is finite; it is positive, finite and sums to one. -/
theorem startRow_pricingOutput_of_ne_top {a ν : ι → ℝ≥0∞} (ha : ∀ j, 0 < a j)
    (hν : ∀ j, 0 < ν j) (hν1 : ∑' j, ν j = 1) (hT : (∑' j, ν j * a j) ≠ ⊤) :
    (∀ j, 0 < ν j * a j / (∑' i, ν i * a i) ∧ ν j * a j / (∑' i, ν i * a i) ≠ ⊤) ∧
      ∑' j, ν j * a j / (∑' i, ν i * a i) = 1 ∧
      ∀ j, ν j * a j / (∑' i, ν i * a i) *
        (∑' i, ν i * a i / (∑' k, ν k * a k) / a i)⁻¹ / a j = ν j := by
  set T := ∑' i, ν i * a i
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hle : ∀ j, ν j * a j ≤ T := fun j => ENNReal.le_tsum j
  have haT : ∀ j, a j ≠ ⊤ := fun j hj => hT (top_unique ((hle j).trans' (by
    rw [hj, ENNReal.mul_top (hν j).ne'])))
  have hT0 : T ≠ 0 := ((ENNReal.mul_pos (hν j₀).ne' (ha j₀).ne').trans_le (hle j₀)).ne'
  have hH : ∑' i, ν i * a i / T / a i = T⁻¹ := by
    have : ∀ i, ν i * a i / T / a i = ν i * T⁻¹ := fun i => by
      simp only [div_eq_mul_inv]
      rw [mul_right_comm, mul_assoc (ν i), ENNReal.mul_inv_cancel (ha i).ne' (haT i), mul_one]
    simp_rw [this, ENNReal.tsum_mul_right, hν1, one_mul]
  refine ⟨fun j => ⟨ENNReal.div_pos (ENNReal.mul_pos (hν j).ne' (ha j).ne').ne' hT,
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      (hν1 ▸ ENNReal.le_tsum j)) (haT j)) hT0⟩, ?_, fun j => ?_⟩
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hT0 hT]
  · rw [hH, inv_inv, ENNReal.div_mul_cancel hT0 hT,
      ENNReal.mul_div_cancel_right (ha j).ne' (haT j)]

omit [Countable ι] [Nonempty ι] in
/-- The production charge of a start production is positive at a positive start charge. -/
theorem startProdCharge_pos (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) {γ₀ : ι → ℝ≥0} (hγ₀ : ∀ j, 0 < γ₀ j) (j : ι) :
    0 < startProdCharge G s γ m γ₀ j :=
  (ENNReal.coe_pos.mpr (hγ₀ j)).trans_le le_self_add

/-- **Countable unions: mixture weights are realised iff `Σ_j ν_j Γ̄^⊔_j < ∞`.** At positive start
charges and mixture weights `ν` in the open simplex over countably many summands, a start rule's
shares (positive, finite, summing to one) whose pricing output at the start is `ν` exists iff
`Σ_j ν_j Γ̄^⊔_j` is finite; the summands' charges and shares are arbitrary. -/
theorem sigmaStart_exists_startShares_iff (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) {γ₀ : ι → ℝ≥0} (hγ₀ : ∀ j, 0 < γ₀ j)
    {ν : ι → ℝ≥0∞} (hν : ∀ j, 0 < ν j) (hν1 : ∑' j, ν j = 1) :
    (∃ m₀ : ι → ℝ≥0∞, (∀ j, 0 < m₀ j ∧ m₀ j ≠ ⊤) ∧ ∑' j, m₀ j = 1 ∧
      ∀ j, (sigmaStart G s).pricingOutput (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
        ((sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀)
          (sigmaStartRows G s m m₀)) none j = ν j) ↔
      ∑' j, ν j * startProdCharge G s γ m γ₀ j ≠ ⊤ := by
  have ha := startProdCharge_pos (G := G) (s := s) γ m hγ₀
  constructor
  · rintro ⟨m₀, -, h1, hpo⟩
    simp_rw [sigmaStart_pricingOutput_none] at hpo
    exact (startRow_eq_of_pricingOutput ha hν hν1 h1 hpo).1
  · intro hT
    obtain ⟨hpos, h1, hpo⟩ := startRow_pricingOutput_of_ne_top ha hν hν1 hT
    exact ⟨_, hpos, h1, fun j => by rw [sigmaStart_pricingOutput_none]; exact hpo j⟩

/-- **Countable unions: the realising start row is unique**, `m₀_j = ν_j Γ̄^⊔_j / Σ_i ν_i Γ̄^⊔_i`,
and the start's least fixed point is `Σ_i ν_i Γ̄^⊔_i`, at positive start charges and mixture
weights in the open simplex. -/
theorem sigmaStart_startShares_eq_of_pricingOutput (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) {γ₀ : ι → ℝ≥0} (hγ₀ : ∀ j, 0 < γ₀ j)
    {ν : ι → ℝ≥0∞} (hν : ∀ j, 0 < ν j) (hν1 : ∑' j, ν j = 1) {m₀ : ι → ℝ≥0∞}
    (h1 : ∑' j, m₀ j = 1)
    (hpo : ∀ j, (sigmaStart G s).pricingOutput (sigmaStartRows G s γ γ₀)
      (sigmaStartRows G s m m₀) ((sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀)
        (sigmaStartRows G s m m₀)) none j = ν j) :
    (∀ j, m₀ j = ν j * startProdCharge G s γ m γ₀ j /
      ∑' i, ν i * startProdCharge G s γ m γ₀ i) ∧
    (sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
      none = ∑' i, ν i * startProdCharge G s γ m γ₀ i := by
  simp_rw [sigmaStart_pricingOutput_none] at hpo
  obtain ⟨-, hH, hsp⟩ := startRow_eq_of_pricingOutput
    (startProdCharge_pos (G := G) (s := s) γ m hγ₀) hν hν1 h1 hpo
  exact ⟨hsp, by rw [chargedLfp_sigmaStart_none, hH]⟩

/-- **Countable unions** (the clause whole): at positive start charges and mixture weights `ν` in
the open simplex, a realising start row of shares exists iff `Σ_j ν_j Γ̄^⊔_j < ∞`; every realising
start row is `ν_j Γ̄^⊔_j / Σ_i ν_i Γ̄^⊔_i`, and the start's least fixed point is the sum. -/
theorem sigmaStart_mixture (γ : ∀ j R, (G j).Production R → ℝ≥0)
    (m : ∀ j R, (G j).Production R → ℝ≥0∞) {γ₀ : ι → ℝ≥0} (hγ₀ : ∀ j, 0 < γ₀ j)
    {ν : ι → ℝ≥0∞} (hν : ∀ j, 0 < ν j) (hν1 : ∑' j, ν j = 1) :
    ((∃ m₀ : ι → ℝ≥0∞, (∀ j, 0 < m₀ j ∧ m₀ j ≠ ⊤) ∧ ∑' j, m₀ j = 1 ∧
      ∀ j, (sigmaStart G s).pricingOutput (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
        ((sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀)
          (sigmaStartRows G s m m₀)) none j = ν j) ↔
      ∑' j, ν j * startProdCharge G s γ m γ₀ j ≠ ⊤) ∧
    ∀ m₀ : ι → ℝ≥0∞, ∑' j, m₀ j = 1 →
      (∀ j, (sigmaStart G s).pricingOutput (sigmaStartRows G s γ γ₀)
        (sigmaStartRows G s m m₀) ((sigmaStart G s).chargedLfp
          (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)) none j = ν j) →
      (∀ j, m₀ j = ν j * startProdCharge G s γ m γ₀ j /
        ∑' i, ν i * startProdCharge G s γ m γ₀ i) ∧
      (sigmaStart G s).chargedLfp (sigmaStartRows G s γ γ₀) (sigmaStartRows G s m m₀)
        none = ∑' i, ν i * startProdCharge G s γ m γ₀ i :=
  ⟨sigmaStart_exists_startShares_iff γ m hγ₀ hν hν1,
    fun _ h1 hpo => sigmaStart_startShares_eq_of_pricingOutput γ m hγ₀ hν hν1 h1 hpo⟩

end SigmaStart

end CountableSkeleton

end PricedGrammars

end
