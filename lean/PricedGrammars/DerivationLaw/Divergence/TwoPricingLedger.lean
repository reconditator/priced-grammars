/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.MaskShares

/-!
# The divergence between two pricings: the ledger and its pricing form

Two pricings of one skeleton draw rows `P` and `Q` (each the output of a priced grammar, or the
rows a cut pricing draws on the whole skeleton). This file assembles, at such a pair and from a
start `s`, the divergence of the derivation law of `P` from that of `Q`:

* the ledger `KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`, finite, nonnegative, zero exactly when the
  rows agree where `P` visits, which is every rule reachable from `s`;
* the pricing form of each row divergence: when `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))` and
  `Q(p|R) = m′_p·Γ̄′(R)/(n_R·Γ̄′(p))`,
  `KL_R(P ‖ Q) = ln(Γ̄(R)/Γ̄′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln Γ̄′(·) − ln Γ̄(·)⟩_R`,
  with the code-length statistic `−ln P(p|R) = ln(n_R·Γ̄(p)/(m_p·Γ̄(R)))` and the log-ratio
  statistic `ln(P(p|R)/Q(p|R)) = ln(m_p·Γ̄(R)·Γ̄′(p)/(m′_p·Γ̄′(R)·Γ̄(p)))`;
* the same at the pricing of a mask read from a start: the rows of the mask's pricing extended by
  zero, whose tree-law visitation vanishes off the rules the start reaches through kept productions.

## Main results

* `Skeleton.log_div_eq_of_forms` — the pointwise log-ratio of two priced rows.
* `Skeleton.log_div_eq_of_drawnTriple`,
  `Skeleton.rowKL_eq_log_add_pricedAvg_of_drawnTriple`,
  `Skeleton.rowKL_eq_log_add_pricedAvg_of_equalShares`,
  `Skeleton.codeStat_eq_log_of_drawnTriple`,
  `Skeleton.logRatioStat_eq_log_of_drawnTriple`
  — the pricing form at two drawn triples.
* `Skeleton.codeStat_eq_log_of_maskPricing`,
  `Skeleton.logRatioStat_eq_log_of_maskPricing`,
  `Skeleton.rowKL_eq_of_maskPricing` — the pricing form at the pricing of a mask.

The ledger itself — the tree-law visitation as a Neumann series, the summable divergence series,
`KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`, its sign and its equality case — is the general one,
read at drawn rows: `Skeleton.hasSum_treeLawVisitation` in
`PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence`, and
`Skeleton.summable_prob_mul_log_ratio`, `Skeleton.treeDivergence_eq_sum_treeLawVisitation`,
`Skeleton.treeDivergence_nonneg`, `Skeleton.treeDivergence_eq_zero_iff_of_treeLawVisitation`
in `PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger`. At the pricing of a mask
the tree-law visitation vanishes off the rules the start reaches through kept productions
(`Skeleton.treeLawVisitation_eq_zero_of_not_mem_maskReach`, in
`PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport`).

## Modeling decisions

* **Rows are read, never edited.** Every statement is about the rows the pricings output; no
  probability is formed or reweighted.
* **The mask convention.** At the pricing of a mask the rows vanish on the masked productions;
  every average is under `P`, so a masked production contributes `0` whatever value its statistic
  carries, and the per-production identities are stated on the kept productions.

## Scope

The second law is always strictly positive (a pricing output or drawn rows). Off the rules the start
reaches through kept productions nothing about the rows `P` is read; only the row divergence asks
that `P` be proper. The pricing of a mask is read only at a kept set (a mask keeping a production at
every rule).

## Tags

Kullback–Leibler divergence, pricing, tree-law visitation, ledger, mask
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Pointwise algebra of priced rows -/

/-- **The log-ratio of two priced rows.** If `x = m·Γ/(n·w)` and `y = m′·Γ′/(n·w′)` are nonzero
and `n ≠ 0`, then `ln(x/y) = ln(Γ/Γ′) + (ln m − ln m′) + (ln w′ − ln w)`. -/
theorem log_div_eq_of_forms {n x y m Γ w m' Γ' w' : ℝ} (hn : n ≠ 0)
    (hx : x = m * Γ / (n * w)) (hy : y = m' * Γ' / (n * w')) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    Real.log (x / y)
      = Real.log (Γ / Γ') + (Real.log m - Real.log m') + (Real.log w' - Real.log w) := by
  have hm : m ≠ 0 := fun h => hx0 (by rw [hx, h, zero_mul, zero_div])
  have hΓ : Γ ≠ 0 := fun h => hx0 (by rw [hx, h, mul_zero, zero_div])
  have hw : w ≠ 0 := fun h => hx0 (by rw [hx, h, mul_zero, div_zero])
  have hm' : m' ≠ 0 := fun h => hy0 (by rw [hy, h, zero_mul, zero_div])
  have hΓ' : Γ' ≠ 0 := fun h => hy0 (by rw [hy, h, mul_zero, zero_div])
  have hw' : w' ≠ 0 := fun h => hy0 (by rw [hy, h, mul_zero, div_zero])
  have hxy : x / y = Γ / Γ' * (m / m') * (w' / w) := by
    rw [hx, hy]
    field_simp
  rw [hxy, Real.log_mul (mul_ne_zero (div_ne_zero hΓ hΓ') (div_ne_zero hm hm'))
      (div_ne_zero hw' hw), Real.log_mul (div_ne_zero hΓ hΓ') (div_ne_zero hm hm'),
    Real.log_div hm hm', Real.log_div hw' hw]

/-- **The code length of a priced row**: if `x = m·Γ/(n·w)` then `−ln x = ln(n·w/(m·Γ))`. -/
theorem neg_log_eq_of_form {n x m Γ w : ℝ} (hx : x = m * Γ / (n * w)) :
    -Real.log x = Real.log (n * w / (m * Γ)) := by
  rw [hx, ← Real.log_inv, inv_div]

/-- **The log-ratio of two priced rows, without cancellation**: if `x = m·Γ/(n·w)`,
`y = m′·Γ′/(n·w′)` and `n ≠ 0`, then `ln(x/y) = ln(m·Γ·w′/(m′·Γ′·w))`. -/
theorem log_div_eq_log_of_forms {n x y m Γ w m' Γ' w' : ℝ} (hn : n ≠ 0)
    (hx : x = m * Γ / (n * w)) (hy : y = m' * Γ' / (n * w')) :
    Real.log (x / y) = Real.log (m * Γ * w' / (m' * Γ' * w)) := by
  congr 1
  rw [hx, hy]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (m * Γ * w' * (m'⁻¹ * Γ'⁻¹ * w⁻¹)) * mul_inv_cancel₀ hn

/-! ### The rows of a drawn triple and of a mask -/

/-! ### The ledger at two priced laws -/


/-! ### The pricing form at two drawn triples -/

/-- The pointwise log-ratio of two rows priced from drawn triples `(m, Γ, w)` and `(m′, Γ′, w′)`:
`ln(P(p|R)/Q(p|R)) = ln(Γ(R)/Γ′(R)) + (ln m_p − ln m′_p) + (ln w′(p) − ln w(p))`, on a skeleton. -/
theorem log_div_eq_of_drawnTriple {P m : G.ProdFun} {Γ : V → ℝ}
    {w : G.ProdFun} {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hP : (∃ P' : G.PricedGrammar, P'.output = P ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧
        P'.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = P ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w)
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') (R : V) (p : G.Production R) :
    Real.log (P R p / Q R p)
      = Real.log (Γ R / Γ' R) + (Real.log (m R p) - Real.log (m' R p))
          + (Real.log (w' R p) - Real.log (w R p)) :=
  log_div_eq_of_forms (Nat.cast_pos.2 (G.n_pos R)).ne'
    (eq_div_of_drawnTriple hP R p) (eq_div_of_drawnTriple hQ R p)
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hP) R p).ne'
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ) R p).ne'

/-- **The pricing form of the row divergence at two drawn triples.** On a skeleton, at rows `P`, `Q`
priced from triples `(m, Γ, w)` and `(m′, Γ′, w′)` (a priced grammar's output with its shares,
solved charges and solved charges through the productions, or a cut pricing's drawn rows with its
cut triple), at every rule `R`: `KL_R(P ‖ Q) = ln(Γ(R)/Γ′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln w′ − ln
w⟩_R`. -/
theorem rowKL_eq_log_add_pricedAvg_of_drawnTriple {P m : G.ProdFun} {Γ : V → ℝ}
    {w : G.ProdFun} {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hP : (∃ P' : G.PricedGrammar, P'.output = P ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧
        P'.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = P ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w)
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') (R : V) :
    VisitKL.rowKL G P Q R =
      Real.log (Γ R / Γ' R) +
        G.pricedAvg P R (fun p => Real.log (m R p) - Real.log (m' R p)) +
        G.pricedAvg P R (fun p => Real.log (w' R p) - Real.log (w R p)) :=
  rowKL_eq_of_log_div₃
    ((Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hP)).2 R)
    _ _ _ fun p _ => log_div_eq_of_drawnTriple hP hQ R p

/-- **The row divergence at two drawn triples at equal shares.** On a skeleton, at rows priced from
drawn triples `(m, Γ, w)` and `(m′, Γ′, w′)` with equal shares on both sides, `KL_R(P ‖ Q) =
ln(Γ(R)/Γ′(R)) + ⟨ln(w′/w)⟩_R` at every rule `R`. -/
theorem rowKL_eq_log_add_pricedAvg_of_equalShares {P m : G.ProdFun} {Γ : V → ℝ}
    {w : G.ProdFun} {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hP : (∃ P' : G.PricedGrammar, P'.output = P ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧
        P'.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = P ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w)
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') (hm : m = G.equalShares)
    (hm' : m' = G.equalShares) (R : V) :
    VisitKL.rowKL G P Q R =
      Real.log (Γ R / Γ' R) + G.pricedAvg P R (fun p => Real.log (w' R p / w R p)) := by
  have hPp := Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hP)
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hP)
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)
  refine rowKL_eq_of_log_div (hPp.2 R) _ _ fun p _ => ?_
  have hw : w R p ≠ 0 := by
    intro h0
    have := eq_div_of_drawnTriple hP R p
    rw [h0, mul_zero, div_zero] at this
    exact (hPpos R p).ne' this
  have hw' : w' R p ≠ 0 := by
    intro h0
    have := eq_div_of_drawnTriple hQ R p
    rw [h0, mul_zero, div_zero] at this
    exact (hQpos R p).ne' this
  rw [log_div_eq_of_drawnTriple hP hQ R p, hm, hm', Real.log_div hw' hw]
  simp [equalShares, unitCharge]

/-- **The code-length statistic at a drawn triple**: at rows priced from a drawn triple
`(m, Γ, w)`, the code-length statistic of a production is `ln(n_R·w(p)/(m_p·Γ(R)))`. -/
theorem codeStat_eq_log_of_drawnTriple {P m : G.ProdFun} {Γ : V → ℝ} {w : G.ProdFun}
    (hP : (∃ P' : G.PricedGrammar, P'.output = P ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧
        P'.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = P ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w)
          (R : V) (p : G.Production R) :
    G.codeStat P R p = Real.log ((G.n R : ℝ) * w R p / (m R p * Γ R)) :=
  neg_log_eq_of_form (eq_div_of_drawnTriple hP R p)

/-- **The log-ratio statistic at two drawn triples**: on a skeleton, at rows priced from drawn
triples `(m, Γ, w)` and `(m′, Γ′, w′)`, the log-ratio statistic of a production is
`ln(m_p·Γ(R)·w′(p)/(m′_p·Γ′(R)·w(p)))`. -/
theorem logRatioStat_eq_log_of_drawnTriple {P m : G.ProdFun} {Γ : V → ℝ}
    {w : G.ProdFun} {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hP : (∃ P' : G.PricedGrammar, P'.output = P ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧
        P'.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = P ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w)
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') (R : V) (p : G.Production R) :
    G.logRatioStat P Q R p = Real.log (m R p * Γ R * w' R p / (m' R p * Γ' R * w R p)) :=
  log_div_eq_log_of_forms (Nat.cast_pos.2 (G.n_pos R)).ne'
    (eq_div_of_drawnTriple hP R p) (eq_div_of_drawnTriple hQ R p)

/-! ### The ledger and the pricing form at the pricing of a mask -/

omit [DecidableEq V] in
/-- **The code-length statistic at the pricing of a mask.** Let `P` be rows equal to the pricing of
a mask `A`, a kept set (extended by zero), on every rule the start reaches through kept productions.
At every such rule `R` and kept production `p`, the code-length statistic is
`ln(n_R·Γ̄(p)/(m_p·Γ̄(R)))`, with `m` the shares on the kept productions, `Γ̄` the from-zero solve
of the mask at the charge `γ` and `Γ̄(p)` the solved charge through `p` at it. -/
theorem codeStat_eq_log_of_maskPricing {s : V} {A : G.KeptSet}
    {γ : G.ProdFun} {m : ∀ R, (G.maskSub A).Production R → ℝ} {P : G.ProdFun}
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {R : V} (hR : R ∈ (G.maskSub A).reachSet s)
    (p : G.Production R) (hp : p ∈ A R) :
    G.codeStat P R p =
      Real.log ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p /
        (m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R)) := by
  have hform : P R p = m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R
      / ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p) := by
    rw [hPA R hR p, maskLaw_eq_of_mem γ A m hp]
  exact neg_log_eq_of_form hform

/-- **The log-ratio statistic at the pricing of a mask against a drawn triple.** Let `P` be rows
equal to the pricing of a mask `A`, a kept set (extended by zero), on every rule the start reaches
through kept productions, and `Q` rows priced from a drawn triple `(m′, Γ′, w′)`. At every such rule
`R` and kept production `p`, the log-ratio statistic is `ln(m_p·Γ̄(R)·w′(p)/(m′_p·Γ′(R)·Γ̄(p)))`,
with `m` the shares on the kept productions, `Γ̄` the from-zero solve of the mask at the charge `γ`
and `Γ̄(p)` the solved charge through `p` at it. -/
theorem logRatioStat_eq_log_of_maskPricing {s : V} {A : G.KeptSet}
    {γ : G.ProdFun} {m : ∀ R, (G.maskSub A).Production R → ℝ} {P : G.ProdFun}
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') {R : V} (hR : R ∈
        (G.maskSub A).reachSet s) (p : G.Production R) (hp : p ∈ A R) :
    G.logRatioStat P Q R p =
      Real.log (m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R * w' R p /
        (m' R p * Γ' R * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p)) := by
  have hn : (G.n R : ℝ) ≠ 0 := (Nat.cast_pos.2 (G.n_pos R)).ne'
  have hform : P R p = m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R
      / ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p) := by
    rw [hPA R hR p, maskLaw_eq_of_mem γ A m hp]
  exact log_div_eq_log_of_forms hn hform (eq_div_of_drawnTriple hQ R p)

/-- **The row divergence at the pricing of a mask against a drawn triple.** Let `P` be proper rows
equal to the pricing of a mask `A`, a kept set (extended by zero), on every rule the start reaches
through kept productions, and `Q` rows priced from a drawn triple `(m′, Γ′, w′)`. At every such rule
`R`, `KL_R(P ‖ Q) = ln(Γ̄(R)/Γ′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln w′ − ln Γ̄(·)⟩_R` in the mask's
convention, with `m` the shares on the kept productions, `Γ̄` the from-zero solve of the mask at the
charge `γ` and `Γ̄(p)` the solved charge through `p` at it. -/
theorem rowKL_eq_of_maskPricing {s : V} {A : G.KeptSet}
    {γ : G.ProdFun} {m : ∀ R, (G.maskSub A).Production R → ℝ} {P : G.ProdFun}
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (hPp : G.IsProperLaw P)
    {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w') {R : V} (hR : R ∈ (G.maskSub A).reachSet s) :
    VisitKL.rowKL G P Q R =
      Real.log (G.maskChargedLfp γ A m R / Γ' R) +
        G.pricedAvg P R (fun p =>
          G.maskExtend A (fun T q => Real.log (m T q)) R p - Real.log (m' R p)) +
        G.pricedAvg P R (fun p =>
          Real.log (w' R p)
              - Real.log (G.prodChargeFun γ (G.maskChargedLfp γ A m) R p)) := by
  have hQd := isDrawnRows_of_drawnTriple hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQd
  have hn : (G.n R : ℝ) ≠ 0 := (Nat.cast_pos.2 (G.n_pos R)).ne'
  have hoff : ∀ p : G.Production R, p ∉ A R → P R p = 0 := fun p hp => by
    rw [hPA R hR p]
    exact G.maskExtend_of_notMem A _ hp
  refine rowKL_eq_of_log_div₃ (hPp.2 R) _ _ _ fun p hp0 => ?_
  have hp : p ∈ A R := by
    by_contra hn'
    exact hp0 (hoff p hn')
  have hform : P R p = m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R
      / ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p) := by
    rw [hPA R hR p, maskLaw_eq_of_mem γ A m hp]
  rw [G.maskExtend_of_mem A _ hp]
  exact log_div_eq_of_forms hn hform (eq_div_of_drawnTriple hQ R p) hp0 (hQpos R p).ne'

end Skeleton

end PricedGrammars
