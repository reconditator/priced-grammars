/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
import Mathlib.Data.ENNReal.Inv

/-!
# The product of upper semicomputable families of points of `[0, ∞]`

The product of two lower semicomputable families is lower semicomputable
(`ENNReal.IsLowerSemicomputable.mul`) with no condition, because a supremum of products of lower
approximations reaches the product in every case of `[0, ∞]`. From above the statement carries
one condition: where one factor is `∞` and the other `0` the product is `0`, while an upper
approximation of the first factor is `∞`. Away from that case the infimum of the products of
upper approximations is the product.

## Main results

* `ENNReal.IsUpperSemicomputable.mul` — the product of two upper semicomputable families is upper
  semicomputable when at no index one factor is `∞` while the other is `0`.
* `ENNReal.IsComputable.mul` — the product of two computable families is computable under the
  same condition.

## Modeling decisions

* The families and the notions are those of `PricedGrammars.Classical.Computability.Semicomputable`:
  infima and suprema of computable double families of fraction codes, uniform in the index.
* The condition is stated index by index as two implications, `x i = ∞ → y i ≠ 0` and
  `y i = ∞ → x i ≠ 0`; it holds in particular wherever both factors are finite.

## Scope

Only the two closure statements are proved. Whether the product of two upper semicomputable families
can fail to be upper semicomputable when the condition fails at some index is not stated here.

## Tags

upper semicomputable, computable, product, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open FracCode

namespace ENNReal

variable {ι : Type*} [Primcodable ι] {x y : ι → ℝ≥0∞}

/-- **The product of two upper semicomputable families is upper semicomputable** when at no index
one factor is `∞` while the other is `0`. -/
theorem IsUpperSemicomputable.mul (hx : IsUpperSemicomputable x)
    (hy : IsUpperSemicomputable y) (h : ∀ i, (x i = ⊤ → y i ≠ 0) ∧ (y i = ⊤ → x i ≠ 0)) :
    IsUpperSemicomputable fun i ↦ x i * y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_mul ha hb, fun i ↦ ?_⟩
  simp only [ENNReal.ofFracCode_mul]
  rw [iInf_unpair fun n m ↦ ofFracCode (a i n) * ofFracCode (b i m)]
  refine le_antisymm (le_iInf₂ fun n m ↦ mul_le_mul' ?_ ?_) ?_
  · rw [hxa i]; exact iInf_le _ n
  · rw [hyb i]; exact iInf_le _ m
  by_cases htop : x i * y i = ⊤
  · rw [htop]; exact le_top
  have hxt : x i ≠ ⊤ := fun hx ↦ htop (by rw [hx, top_mul ((h i).1 hx)])
  have hyt : y i ≠ ⊤ := fun hy ↦ htop (by rw [hy, mul_top ((h i).2 hy)])
  have hx' : ∃ n, ofFracCode (a i n) ≠ ⊤ := by
    have := hxt.lt_top
    rw [hxa i, iInf_lt_iff] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn.ne⟩
  have hy' : ∃ m, ofFracCode (b i m) ≠ ⊤ := by
    have := hyt.lt_top
    rw [hyb i, iInf_lt_iff] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm.ne⟩
  have e1 : x i = ⨅ p : ℕ × ℕ, ofFracCode (a i p.1) := by
    rw [hxa i, iInf_prod]; simp only [iInf_const]
  have e2 : y i = ⨅ p : ℕ × ℕ, ofFracCode (b i p.2) := by
    rw [hyb i, iInf_prod]; exact (iInf_const (ι := ℕ)).symm
  have hprod : x i * y i =
      ⨅ p : ℕ × ℕ, ofFracCode (a i p.1) * ofFracCode (b i p.2) := by
    rw [e1, e2]
    refine iInf_mul_iInf ?_ ?_ fun p q ↦ ⟨(p.1, q.2), le_rfl⟩
    · obtain ⟨n, hn⟩ := hx'; exact ⟨(n, 0), hn⟩
    · obtain ⟨m, hm⟩ := hy'; exact ⟨(0, m), hm⟩
  rw [hprod, iInf_prod]

/-- **The product of two computable families is computable** when at no index one factor is `∞`
while the other is `0`. -/
theorem IsComputable.mul (hx : IsComputable x) (hy : IsComputable y)
    (h : ∀ i, (x i = ⊤ → y i ≠ 0) ∧ (y i = ⊤ → x i ≠ 0)) :
    IsComputable fun i ↦ x i * y i :=
  ⟨hx.1.mul hy.1, hx.2.mul hy.2 h⟩

end ENNReal
