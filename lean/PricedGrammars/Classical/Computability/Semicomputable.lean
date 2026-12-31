/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Topology.Order.Real
public import PricedGrammars.Classical.Computability.FractionCode
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.Order.MonotoneConvergence
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Lower semicomputable, upper semicomputable and computable families of points of `[0, ∞]`

A family `x : ι → ℝ≥0∞` over a coded index type is lower semicomputable when a computable
double family of fraction codes `c : ι → ℕ → FracCode` has `x i = ⨆ n, ofFracCode (c i n)` at
every index, upper semicomputable when one has `x i = ⨅ n, ofFracCode (c i n)`, and computable
when it is both. The index is part of the definition, so each notion is uniform in the index;
a single point is a family over `Unit`.

## Main definitions

* `ENNReal.IsLowerSemicomputable`, `ENNReal.IsUpperSemicomputable`, `ENNReal.IsComputable` —
  the three notions, for a family over a `Primcodable` index.

## Main results

* `ENNReal.isComputable_ofFracCode` — a computable family of fraction codes names a computable
  family.
* `ENNReal.IsLowerSemicomputable.of_tendsto`, `ENNReal.IsUpperSemicomputable.of_tendsto` — a
  computable double family of codes whose values are monotone (antitone) in the second index
  and tend to `x i` shows `x` lower (upper) semicomputable.
* `ENNReal.IsLowerSemicomputable.comp`, `ENNReal.IsUpperSemicomputable.comp`,
  `ENNReal.IsComputable.comp` — a family read through a computable map of indices.
* `ENNReal.IsLowerSemicomputable.iSup`, `ENNReal.IsUpperSemicomputable.iInf` — the supremum
  (infimum) over `n` of a family over `ι × ℕ` that is lower (upper) semicomputable.
* `ENNReal.IsLowerSemicomputable.add`, `ENNReal.IsUpperSemicomputable.add`,
  `ENNReal.IsComputable.add` — sums, with no hypothesis.
* `ENNReal.IsLowerSemicomputable.mul` — products of lower semicomputable families;
  `ENNReal.IsLowerSemicomputable.ofFracCode_mul`, `ENNReal.IsUpperSemicomputable.ofFracCode_mul`,
  `ENNReal.IsComputable.ofFracCode_mul` — scaling by a computable family of fraction codes;
  the last two under the hypothesis that no scaling code is `none`.
* `ENNReal.IsLowerSemicomputable.inv`, `ENNReal.IsUpperSemicomputable.inv`,
  `ENNReal.IsComputable.inv` — the inverse exchanges the two sides.
* `ENNReal.IsUpperSemicomputable.sub` — upper minus lower is upper semicomputable, under the
  hypothesis that at every index one of the two values is finite;
  `ENNReal.IsLowerSemicomputable.sub` — lower minus upper is lower semicomputable, with no
  hypothesis; `ENNReal.IsComputable.sub` — both, under the same finiteness hypothesis.
* `ENNReal.isComputable_iff_exists_fracCode_modulus`, `ENNReal.isComputable_iff_exists_modulus`
  — for a family with finite values, computable is the same as: a computable double family of
  fractions is within `2⁻¹ ^ k` of `x i` at every `i` and `k`.
* `ENNReal.isLowerSemicomputable_iff_rePred`, `ENNReal.isUpperSemicomputable_iff_rePred` —
  lower (upper) semicomputable is the same as: the pairs of an index and a fraction strictly
  below (above) the value form a recursively enumerable predicate.
* `ENNReal.isLowerSemicomputable_ofFracCode_div_iff`,
  `ENNReal.isUpperSemicomputable_ofFracCode_div_iff`, `ENNReal.isComputable_ofFracCode_div_iff`
  — for a fraction code `q` naming a point that is neither `0` nor `∞`, the family
  `ofFracCode q / x i` is lower semicomputable exactly when `x` is upper semicomputable, upper
  exactly when `x` is lower, and computable exactly when `x` is.
* `ENNReal.iInf_sub`, `ENNReal.iInf_sub_iSup`, `ENNReal.le_of_forall_le_add_inv_two_pow`,
  `FracCode.computable₂_map₂_unpair` — the facts used: an infimum minus a constant over a nonempty
  index, an infimum minus a supremum when one of them is finite, comparison up to every `2⁻¹ ^ k`,
  and the computability of a binary primitive recursive function of codes read at the two components
  of an index. The search form of a recursively enumerable predicate is
  `rePred_iff_exists_computable₂`.

## Modeling decisions

* Values are in `ℝ≥0∞`, and `∞` is a point like any other: the code `none` names it, so a
  family may take the value `∞` and still be computable in the sense here. Where a statement
  assumes finite values, the hypothesis is explicit.
* The approximating codes are not asked to be monotone: a supremum or an infimum of any
  computable double family of codes qualifies. `ENNReal.IsLowerSemicomputable.of_tendsto`
  and `ENNReal.IsUpperSemicomputable.of_tendsto` are the entry points for monotone limits.
* Fractions are the fraction codes `FracCode`, pairs of naturals read through
  `ENNReal.ofFracCode`, not the rationals of Mathlib under their code.
* The modulus form `ENNReal.isComputable_iff_exists_modulus` is stated in `ℝ` through
  `ENNReal.toReal`, with numerators `a i k` and denominators `d i k + 1`;
  `ENNReal.isComputable_iff_exists_fracCode_modulus` is the same statement inside `ℝ≥0∞`.
* Subtraction is the truncated subtraction of `ℝ≥0∞`, with `∞ - ∞ = 0`.

## Scope

* No statement is made about products or scalings of upper semicomputable families beyond
  scaling by codes other than `none`, about minima and maxima, or about infinite sums other
  than through `ENNReal.IsLowerSemicomputable.iSup`.
* `ENNReal.IsUpperSemicomputable.sub` and `ENNReal.IsComputable.sub` assume that one of the
  two values is finite at every index; the module does not state what happens at an index
  where both are `∞`.
* The two modulus statements assume finite values at every index.
* The three statements on `ofFracCode q / x i` assume that `q` names a point that is neither
  `0` nor `∞`; at those two points nothing is stated.
* The index type is `Primcodable`; the supremum and infimum closures are over `ℕ` only.

## Tags

computable real, lower semicomputable, upper semicomputable, left-c.e. real, modulus,
recursively enumerable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter FracCode

/-- A binary primitive recursive function of codes, applied to two computable double families
read at the two components of the second index, is a computable double family. -/
theorem FracCode.computable₂_map₂_unpair {ι : Type*} [Primcodable ι]
    {op : FracCode → FracCode → FracCode} (hop : Primrec₂ op) {a b : ι → ℕ → FracCode}
    (ha : Computable₂ a) (hb : Computable₂ b) :
    Computable₂ fun i (k : ℕ) ↦ op (a i k.unpair.1) (b i k.unpair.2) :=
  hop.to_comp.comp
    (ha.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    (hb.comp Computable.fst (Computable.snd.comp (Computable.unpair.comp Computable.snd)))

namespace ENNReal

/-- An infimum over a nonempty index minus a constant is the infimum of the differences. -/
theorem iInf_sub {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) (a : ℝ≥0∞) :
    (⨅ i, f i) - a = ⨅ i, (f i - a) := by
  refine le_antisymm (le_iInf fun i ↦ tsub_le_tsub_right (iInf_le f i) a) ?_
  obtain rfl | ha := eq_or_ne a ⊤
  · simp
  obtain hs | hs := eq_or_ne (⨅ i, (f i - a)) 0
  · rw [hs]
    exact zero_le
  · refine ENNReal.le_sub_of_add_le_right ha (le_iInf fun i ↦ ?_)
    have h1 : ⨅ i, (f i - a) ≤ f i - a := iInf_le _ i
    have h2 : a ≤ f i := (tsub_pos_iff_lt.1 ((pos_iff_ne_zero.2 hs).trans_le h1)).le
    calc (⨅ i, (f i - a)) + a ≤ f i - a + a := by gcongr
      _ = f i := tsub_add_cancel_of_le h2

/-- **An infimum minus a supremum** is the infimum of the differences, when one of the two is
finite. -/
theorem iInf_sub_iSup {ι κ : Sort*} [Nonempty ι] [Nonempty κ] (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞)
    (h : (⨅ i, f i) ≠ ⊤ ∨ (⨆ j, g j) ≠ ⊤) :
    (⨅ i, f i) - ⨆ j, g j = ⨅ i, ⨅ j, (f i - g j) := by
  refine le_antisymm
    (le_iInf fun i ↦ le_iInf fun j ↦ tsub_le_tsub (iInf_le f i) (le_iSup g j)) ?_
  by_cases hg : (⨆ j, g j) = ⊤
  · obtain ⟨i, hi⟩ : ∃ i, f i ≠ ⊤ := by
      have h' := h.resolve_right (not_not.2 hg)
      rwa [Ne, iInf_eq_top, not_forall] at h'
    calc ⨅ i, ⨅ j, (f i - g j) ≤ ⨅ j, (f i - g j) := iInf_le _ i
      _ = f i - ⨆ j, g j := (ENNReal.sub_iSup hi).symm
      _ = 0 := by rw [hg, ENNReal.sub_top]
      _ ≤ _ := zero_le
  · rw [iInf_sub]
    refine iInf_mono fun i ↦ ?_
    obtain hi | hi := eq_or_ne (f i) ⊤
    · rw [hi, ENNReal.top_sub hg]
      exact le_top
    · exact (ENNReal.sub_iSup hi).ge

/-- A point that is at most `b + 2⁻¹ ^ k` for every `k` is at most `b`. -/
theorem le_of_forall_le_add_inv_two_pow {a b : ℝ≥0∞} (h : ∀ k : ℕ, a ≤ b + 2⁻¹ ^ k) :
    a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_ne_zero.2 hε.ne')
  exact (h k).trans (by gcongr)

variable {ι κ : Type*} [Primcodable ι] [Primcodable κ] {x y : ι → ℝ≥0∞}

/-- A family of points of `[0, ∞]` is **lower semicomputable** when it is, index by index, the
supremum of a computable double family of fraction codes. -/
def IsLowerSemicomputable (x : ι → ℝ≥0∞) : Prop :=
  ∃ c : ι → ℕ → FracCode, Computable₂ c ∧ ∀ i, x i = ⨆ n, ofFracCode (c i n)

/-- A family of points of `[0, ∞]` is **upper semicomputable** when it is, index by index, the
infimum of a computable double family of fraction codes. -/
def IsUpperSemicomputable (x : ι → ℝ≥0∞) : Prop :=
  ∃ c : ι → ℕ → FracCode, Computable₂ c ∧ ∀ i, x i = ⨅ n, ofFracCode (c i n)

/-- A family of points of `[0, ∞]` is **computable**, uniformly in the index, when it is both
lower and upper semicomputable. -/
def IsComputable (x : ι → ℝ≥0∞) : Prop :=
  IsLowerSemicomputable x ∧ IsUpperSemicomputable x

/-- **A computable family of fraction codes names a computable family.** -/
theorem isComputable_ofFracCode {c : ι → FracCode} (hc : Computable c) :
    IsComputable fun i ↦ ofFracCode (c i) :=
  ⟨⟨fun i _ ↦ c i, hc.comp Computable.fst, fun _ ↦ iSup_const.symm⟩,
    ⟨fun i _ ↦ c i, hc.comp Computable.fst, fun _ ↦ iInf_const.symm⟩⟩

/-- **A monotone computable approximation from below** shows a family lower semicomputable. -/
theorem IsLowerSemicomputable.of_tendsto {c : ι → ℕ → FracCode} (hc : Computable₂ c)
    (hmono : ∀ i, Monotone fun n ↦ ofFracCode (c i n))
    (hlim : ∀ i, Tendsto (fun n ↦ ofFracCode (c i n)) atTop (𝓝 (x i))) :
    IsLowerSemicomputable x :=
  ⟨c, hc, fun i ↦ (iSup_eq_of_tendsto (hmono i) (hlim i)).symm⟩

/-- **An antitone computable approximation from above** shows a family upper
semicomputable. -/
theorem IsUpperSemicomputable.of_tendsto {c : ι → ℕ → FracCode} (hc : Computable₂ c)
    (hanti : ∀ i, Antitone fun n ↦ ofFracCode (c i n))
    (hlim : ∀ i, Tendsto (fun n ↦ ofFracCode (c i n)) atTop (𝓝 (x i))) :
    IsUpperSemicomputable x :=
  ⟨c, hc, fun i ↦ (iInf_eq_of_tendsto (hanti i) (hlim i)).symm⟩

/-- A lower semicomputable family read through a computable map of indices is lower
semicomputable. -/
theorem IsLowerSemicomputable.comp (hx : IsLowerSemicomputable x) {f : κ → ι}
    (hf : Computable f) : IsLowerSemicomputable fun k ↦ x (f k) := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨fun k n ↦ c (f k) n, hc.comp (hf.comp Computable.fst) Computable.snd, fun k ↦ h (f k)⟩

/-- An upper semicomputable family read through a computable map of indices is upper
semicomputable. -/
theorem IsUpperSemicomputable.comp (hx : IsUpperSemicomputable x) {f : κ → ι}
    (hf : Computable f) : IsUpperSemicomputable fun k ↦ x (f k) := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨fun k n ↦ c (f k) n, hc.comp (hf.comp Computable.fst) Computable.snd, fun k ↦ h (f k)⟩

/-- A computable family read through a computable map of indices is computable. -/
theorem IsComputable.comp (hx : IsComputable x) {f : κ → ι} (hf : Computable f) :
    IsComputable fun k ↦ x (f k) :=
  ⟨hx.1.comp hf, hx.2.comp hf⟩

/-- **The supremum of a lower semicomputable double family** is lower semicomputable. -/
theorem IsLowerSemicomputable.iSup {y : ι → ℕ → ℝ≥0∞}
    (hy : IsLowerSemicomputable fun p : ι × ℕ ↦ y p.1 p.2) :
    IsLowerSemicomputable fun i ↦ ⨆ n, y i n := by
  obtain ⟨c, hc, h⟩ := hy
  refine ⟨fun i k ↦ c (i, k.unpair.1) k.unpair.2, ?_, fun i ↦ ?_⟩
  · exact hc.comp
      (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  · rw [iSup_unpair fun n m ↦ ofFracCode (c (i, n) m)]
    exact iSup_congr fun n ↦ h (i, n)

/-- **The infimum of an upper semicomputable double family** is upper semicomputable. -/
theorem IsUpperSemicomputable.iInf {y : ι → ℕ → ℝ≥0∞}
    (hy : IsUpperSemicomputable fun p : ι × ℕ ↦ y p.1 p.2) :
    IsUpperSemicomputable fun i ↦ ⨅ n, y i n := by
  obtain ⟨c, hc, h⟩ := hy
  refine ⟨fun i k ↦ c (i, k.unpair.1) k.unpair.2, ?_, fun i ↦ ?_⟩
  · exact hc.comp
      (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  · rw [iInf_unpair fun n m ↦ ofFracCode (c (i, n) m)]
    exact iInf_congr fun n ↦ h (i, n)

/-- **The sum of two lower semicomputable families** is lower semicomputable. -/
theorem IsLowerSemicomputable.add (hx : IsLowerSemicomputable x)
    (hy : IsLowerSemicomputable y) : IsLowerSemicomputable fun i ↦ x i + y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_add ha hb, fun i ↦ ?_⟩
  simp only [ofFracCode_add]
  rw [iSup_unpair fun n m ↦ ofFracCode (a i n) + ofFracCode (b i m), hxa, hyb,
    ENNReal.iSup_add]
  exact iSup_congr fun n ↦ ENNReal.add_iSup _

/-- **The sum of two upper semicomputable families** is upper semicomputable. -/
theorem IsUpperSemicomputable.add (hx : IsUpperSemicomputable x)
    (hy : IsUpperSemicomputable y) : IsUpperSemicomputable fun i ↦ x i + y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_add ha hb, fun i ↦ ?_⟩
  simp only [ofFracCode_add]
  rw [iInf_unpair fun n m ↦ ofFracCode (a i n) + ofFracCode (b i m), hxa, hyb,
    ENNReal.iInf_add]
  exact iInf_congr fun n ↦ ENNReal.add_iInf

/-- The sum of two computable families is computable. -/
theorem IsComputable.add (hx : IsComputable x) (hy : IsComputable y) :
    IsComputable fun i ↦ x i + y i :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

/-- **The product of two lower semicomputable families** is lower semicomputable. -/
theorem IsLowerSemicomputable.mul (hx : IsLowerSemicomputable x)
    (hy : IsLowerSemicomputable y) : IsLowerSemicomputable fun i ↦ x i * y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_mul ha hb, fun i ↦ ?_⟩
  simp only [ofFracCode_mul]
  rw [iSup_unpair fun n m ↦ ofFracCode (a i n) * ofFracCode (b i m), hxa, hyb,
    ENNReal.iSup_mul]
  exact iSup_congr fun n ↦ ENNReal.mul_iSup _ _

/-- A lower semicomputable family scaled by a computable family of fraction codes is lower
semicomputable. -/
theorem IsLowerSemicomputable.ofFracCode_mul {q : ι → FracCode} (hq : Computable q)
    (hx : IsLowerSemicomputable x) : IsLowerSemicomputable fun i ↦ ofFracCode (q i) * x i :=
  (isComputable_ofFracCode hq).1.mul hx

/-- An upper semicomputable family scaled by a computable family of fraction codes, none of
them `none`, is upper semicomputable. -/
theorem IsUpperSemicomputable.ofFracCode_mul {q : ι → FracCode} (hq : Computable q)
    (hfin : ∀ i, q i ≠ none) (hx : IsUpperSemicomputable x) :
    IsUpperSemicomputable fun i ↦ ofFracCode (q i) * x i := by
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨fun i n ↦ FracCode.mul (q i) (c i n),
    primrec₂_mul.to_comp.comp (hq.comp Computable.fst) hc, fun i ↦ ?_⟩
  simp only [ENNReal.ofFracCode_mul]
  rw [h, ENNReal.mul_iInf fun htop ↦ absurd (ofFracCode_eq_top_iff.1 htop) (hfin i)]

/-- A computable family scaled by a computable family of fraction codes, none of them `none`,
is computable. -/
theorem IsComputable.ofFracCode_mul {q : ι → FracCode} (hq : Computable q)
    (hfin : ∀ i, q i ≠ none) (hx : IsComputable x) :
    IsComputable fun i ↦ ofFracCode (q i) * x i :=
  ⟨hx.1.ofFracCode_mul hq, hx.2.ofFracCode_mul hq hfin⟩

/-- The inverse of a lower semicomputable family is upper semicomputable. -/
theorem IsLowerSemicomputable.inv (hx : IsLowerSemicomputable x) :
    IsUpperSemicomputable fun i ↦ (x i)⁻¹ := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨fun i n ↦ FracCode.inv (c i n), primrec_inv.to_comp.comp hc, fun i ↦ by
    simp only [ofFracCode_inv, h, ENNReal.inv_iSup]⟩

/-- The inverse of an upper semicomputable family is lower semicomputable. -/
theorem IsUpperSemicomputable.inv (hx : IsUpperSemicomputable x) :
    IsLowerSemicomputable fun i ↦ (x i)⁻¹ := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨fun i n ↦ FracCode.inv (c i n), primrec_inv.to_comp.comp hc, fun i ↦ by
    simp only [ofFracCode_inv, h, ENNReal.inv_iInf]⟩

/-- The inverse of a computable family is computable. -/
theorem IsComputable.inv (hx : IsComputable x) : IsComputable fun i ↦ (x i)⁻¹ :=
  ⟨hx.2.inv, hx.1.inv⟩

/-- **Upper minus lower is upper semicomputable**, where one of the two values is finite at
every index. -/
theorem IsUpperSemicomputable.sub (hx : IsUpperSemicomputable x)
    (hy : IsLowerSemicomputable y) (h : ∀ i, x i ≠ ⊤ ∨ y i ≠ ⊤) :
    IsUpperSemicomputable fun i ↦ x i - y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_sub ha hb, fun i ↦ ?_⟩
  have hi := h i
  simp only [ofFracCode_sub]
  rw [hxa, hyb] at hi ⊢
  rw [iInf_unpair fun n m ↦ ofFracCode (a i n) - ofFracCode (b i m)]
  exact iInf_sub_iSup _ _ hi

/-- **Lower minus upper is lower semicomputable**, with the truncated subtraction of
`[0, ∞]`. -/
theorem IsLowerSemicomputable.sub (hx : IsLowerSemicomputable x)
    (hy : IsUpperSemicomputable y) : IsLowerSemicomputable fun i ↦ x i - y i := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨_, computable₂_map₂_unpair primrec₂_sub ha hb, fun i ↦ ?_⟩
  simp only [ofFracCode_sub]
  rw [iSup_unpair fun n m ↦ ofFracCode (a i n) - ofFracCode (b i m), hxa, hyb,
    ENNReal.iSup_sub]
  exact iSup_congr fun n ↦ ENNReal.sub_iInf

/-- **The difference of two computable families is computable**, where one of the two values
is finite at every index. -/
theorem IsComputable.sub (hx : IsComputable x) (hy : IsComputable y)
    (h : ∀ i, x i ≠ ⊤ ∨ y i ≠ ⊤) : IsComputable fun i ↦ x i - y i :=
  ⟨hx.1.sub hy.2, hx.2.sub hy.1 h⟩

/-- A fixed fraction, neither `0` nor `∞`, divided by a family is lower semicomputable exactly
when the family is upper semicomputable. -/
theorem isLowerSemicomputable_ofFracCode_div_iff {q : FracCode} (h0 : ofFracCode q ≠ 0)
    (htop : ofFracCode q ≠ ⊤) :
    IsLowerSemicomputable (fun i ↦ ofFracCode q / x i) ↔ IsUpperSemicomputable x := by
  have hq : q ≠ Option.none := fun h ↦ htop (ofFracCode_eq_top_iff.2 h)
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv.ofFracCode_mul (Computable.const q)⟩
  have h' := h.inv.ofFracCode_mul (Computable.const q) fun _ ↦ hq
  have e : (fun i ↦ ofFracCode q * (ofFracCode q / x i)⁻¹) = x :=
    funext fun i ↦ ENNReal.div_div_cancel h0 htop
  rwa [e] at h'

/-- A fixed fraction, neither `0` nor `∞`, divided by a family is upper semicomputable exactly
when the family is lower semicomputable. -/
theorem isUpperSemicomputable_ofFracCode_div_iff {q : FracCode} (h0 : ofFracCode q ≠ 0)
    (htop : ofFracCode q ≠ ⊤) :
    IsUpperSemicomputable (fun i ↦ ofFracCode q / x i) ↔ IsLowerSemicomputable x := by
  have hq : q ≠ Option.none := fun h ↦ htop (ofFracCode_eq_top_iff.2 h)
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv.ofFracCode_mul (Computable.const q) fun _ ↦ hq⟩
  have h' := h.inv.ofFracCode_mul (Computable.const q)
  have e : (fun i ↦ ofFracCode q * (ofFracCode q / x i)⁻¹) = x :=
    funext fun i ↦ ENNReal.div_div_cancel h0 htop
  rwa [e] at h'

/-- A fixed fraction, neither `0` nor `∞`, divided by a family is computable exactly when the
family is. -/
theorem isComputable_ofFracCode_div_iff {q : FracCode} (h0 : ofFracCode q ≠ 0)
    (htop : ofFracCode q ≠ ⊤) :
    IsComputable (fun i ↦ ofFracCode q / x i) ↔ IsComputable x :=
  (and_congr (isLowerSemicomputable_ofFracCode_div_iff h0 htop)
    (isUpperSemicomputable_ofFracCode_div_iff h0 htop)).trans and_comm

/-- **The modulus form inside `[0, ∞]`**: a family with finite values is computable exactly
when a computable double family of fractions is within `2⁻¹ ^ k` of it at every index and
every `k`. -/
theorem isComputable_iff_exists_fracCode_modulus (hx : ∀ i, x i ≠ ⊤) :
    IsComputable x ↔ ∃ q : ι → ℕ → ℕ × ℕ, Computable₂ q ∧ ∀ i k,
      x i ≤ ofFracCode (some (q i k)) + 2⁻¹ ^ k ∧ ofFracCode (some (q i k)) ≤ x i + 2⁻¹ ^ k := by
  have hhalf : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) + 2⁻¹ ^ (k + 1) = 2⁻¹ ^ k := fun k ↦ by
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hpow : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by simp)
  constructor
  · rintro ⟨⟨lo, hlo, hxlo⟩, ⟨hi, hhi, hxhi⟩⟩
    -- the search: a pair of positions where the upper code is within `2⁻¹ ^ k` of the lower
    have hP : ∀ p : ι × ℕ, ∃ n : ℕ, ble (FracCode.sub (hi p.1 n.unpair.1) (lo p.1 n.unpair.2))
        (pow (some (1, 1)) p.2) = true := by
      rintro ⟨i, k⟩
      obtain ⟨n₁, hn₁⟩ : ∃ n, ofFracCode (hi i n) < x i + 2⁻¹ ^ (k + 1) :=
        iInf_lt_iff.1 (hxhi i ▸ ENNReal.lt_add_right (hx i) (hpow _))
      obtain ⟨n₂, hn₂⟩ : ∃ n, x i ≤ ofFracCode (lo i n) + 2⁻¹ ^ (k + 1) := by
        obtain h0 | h0 := eq_or_ne (x i) 0
        · exact ⟨0, h0 ▸ zero_le⟩
        · have hlt := ENNReal.sub_lt_self (hx i) h0 (hpow (k + 1))
          nth_rewrite 2 [hxlo i] at hlt
          obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
          exact ⟨n, tsub_le_iff_right.1 hn.le⟩
      refine ⟨Nat.pair n₁ n₂, ?_⟩
      rw [Nat.unpair_pair, ble_iff, ofFracCode_sub, ofFracCode_pow_half, tsub_le_iff_left]
      calc ofFracCode (hi i n₁) ≤ x i + 2⁻¹ ^ (k + 1) := hn₁.le
        _ ≤ ofFracCode (lo i n₂) + 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) := by gcongr
        _ = ofFracCode (lo i n₂) + 2⁻¹ ^ k := by rw [add_assoc, hhalf]
    have hfind : Computable fun p : ι × ℕ ↦ Nat.find (hP p) := by
      refine Computable.find (Computable.computablePred (Computable.of_eq ?_ fun r ↦
        Bool.decide_eq_true.symm)) hP
      exact primrec₂_ble.to_comp.comp
        (primrec₂_sub.to_comp.comp
          (hhi.comp (Computable.fst.comp Computable.fst)
            (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
          (hlo.comp (Computable.fst.comp Computable.fst)
            (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
        (primrec₂_pow.to_comp.comp (Computable.const (some (1, 1)))
          (Computable.snd.comp Computable.fst))
    refine ⟨fun i k ↦ (hi i (Nat.find (hP (i, k))).unpair.1).getD (0, 0), ?_, fun i k ↦ ?_⟩
    · exact Primrec.option_getD.to_comp.comp
        (hhi.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp hfind)))
        (Computable.const (0, 0))
    · have hn := Nat.find_spec (hP (i, k))
      dsimp only at hn ⊢
      generalize Nat.find (hP (i, k)) = n at hn ⊢
      rw [ble_iff, ofFracCode_sub, ofFracCode_pow_half] at hn
      have hL : ofFracCode (lo i n.unpair.2) ≤ x i := by
        rw [hxlo i]
        exact le_iSup (fun n ↦ ofFracCode (lo i n)) _
      have hH : x i ≤ ofFracCode (hi i n.unpair.1) := hxhi i ▸ iInf_le _ _
      have hLtop : ofFracCode (lo i n.unpair.2) ≠ ⊤ := ne_top_of_le_ne_top (hx i) hL
      obtain ⟨p, hp⟩ : ∃ p, hi i n.unpair.1 = some p := by
        refine Option.ne_none_iff_exists'.1 fun hnone ↦ ?_
        rw [hnone, ofFracCode_none, ENNReal.top_sub hLtop, top_le_iff] at hn
        exact pow_ne_top (by simp) hn
      rw [hp] at hn hH ⊢
      rw [Option.getD_some]
      exact ⟨hH.trans le_self_add,
        (tsub_le_iff_left.1 hn).trans (by gcongr)⟩
  · rintro ⟨q, hq, h⟩
    have hqc : Computable fun p : ι × ℕ ↦ (some (q p.1 (p.2 + 1)) : FracCode) :=
      Computable.option_some.comp
        (hq.comp Computable.fst (Computable.succ.comp Computable.snd))
    have hec : Computable fun p : ι × ℕ ↦ pow (some (1, 1)) (p.2 + 1) :=
      primrec₂_pow.to_comp.comp (Computable.const (some (1, 1)))
        (Computable.succ.comp Computable.snd)
    refine ⟨⟨fun i k ↦ FracCode.sub (some (q i (k + 1))) (pow (some (1, 1)) (k + 1)),
      primrec₂_sub.to_comp.comp hqc hec, fun i ↦ ?_⟩,
      ⟨fun i k ↦ FracCode.add (some (q i (k + 1))) (pow (some (1, 1)) (k + 1)),
        primrec₂_add.to_comp.comp hqc hec, fun i ↦ ?_⟩⟩
    · simp only [ofFracCode_sub, ofFracCode_pow_half]
      refine le_antisymm (le_of_forall_le_add_inv_two_pow fun k ↦ ?_)
        (iSup_le fun k ↦ tsub_le_iff_right.2 (h i (k + 1)).2)
      calc x i ≤ ofFracCode (some (q i (k + 1))) + 2⁻¹ ^ (k + 1) := (h i (k + 1)).1
        _ ≤ ofFracCode (some (q i (k + 1))) - 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) := by
          gcongr
          exact le_tsub_add
        _ = ofFracCode (some (q i (k + 1))) - 2⁻¹ ^ (k + 1) + 2⁻¹ ^ k := by
          rw [add_assoc, hhalf]
        _ ≤ (⨆ k, (ofFracCode (some (q i (k + 1))) - 2⁻¹ ^ (k + 1))) + 2⁻¹ ^ k := by
          gcongr
          exact le_iSup (fun k ↦ ofFracCode (some (q i (k + 1))) - 2⁻¹ ^ (k + 1)) k
    · simp only [ENNReal.ofFracCode_add, ofFracCode_pow_half]
      refine le_antisymm (le_iInf fun k ↦ (h i (k + 1)).1)
        (le_of_forall_le_add_inv_two_pow fun k ↦ ?_)
      calc (⨅ k, (ofFracCode (some (q i (k + 1))) + 2⁻¹ ^ (k + 1)))
          ≤ ofFracCode (some (q i (k + 1))) + 2⁻¹ ^ (k + 1) :=
            iInf_le (fun k ↦ ofFracCode (some (q i (k + 1))) + 2⁻¹ ^ (k + 1)) k
        _ ≤ x i + 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) := by
          gcongr
          exact (h i (k + 1)).2
        _ = x i + 2⁻¹ ^ k := by rw [add_assoc, hhalf]

/-- **The modulus form**: a family with finite values is computable exactly when two
computable double families of naturals `a` and `d` give fractions `a i k / (d i k + 1)` within
`2⁻¹ ^ k` of the real value at every index and every `k`. -/
theorem isComputable_iff_exists_modulus (hx : ∀ i, x i ≠ ⊤) :
    IsComputable x ↔ ∃ a d : ι → ℕ → ℕ, Computable₂ a ∧ Computable₂ d ∧
      ∀ i k, |(x i).toReal - a i k / (d i k + 1)| ≤ 2⁻¹ ^ k := by
  have key : ∀ (i : ι) (p : ℕ × ℕ) (k : ℕ),
      (x i ≤ ofFracCode (some p) + 2⁻¹ ^ k ∧ ofFracCode (some p) ≤ x i + 2⁻¹ ^ k) ↔
        |(x i).toReal - p.1 / (p.2 + 1)| ≤ 2⁻¹ ^ k := by
    intro i p k
    have hQ : ofFracCode (some p) ≠ ⊤ := ofFracCode_some_ne_top p
    have he : (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := pow_ne_top (by simp)
    have hQr : (ofFracCode (some p)).toReal = p.1 / (p.2 + 1) := by
      rw [ofFracCode_some_eq_coe, ENNReal.coe_toReal]
      push_cast
      rfl
    have her : ((2⁻¹ : ℝ≥0∞) ^ k).toReal = 2⁻¹ ^ k := by simp
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← hQr, ← her,
      ← ENNReal.toReal_add hQ he, ← ENNReal.toReal_add (hx i) he,
      ENNReal.toReal_le_toReal (hx i) (add_ne_top.2 ⟨hQ, he⟩),
      ENNReal.toReal_le_toReal hQ (add_ne_top.2 ⟨hx i, he⟩)]
  rw [isComputable_iff_exists_fracCode_modulus hx]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨fun i k ↦ (q i k).1, fun i k ↦ (q i k).2, Computable.fst.comp hq,
      Computable.snd.comp hq, fun i k ↦ (key i (q i k) k).1 (h i k)⟩
  · rintro ⟨a, d, ha, hd, h⟩
    exact ⟨fun i k ↦ (a i k, d i k), ha.pair hd, fun i k ↦ (key i (a i k, d i k) k).2 (h i k)⟩

/-- **The recursively enumerable cut**: a family is lower semicomputable exactly when the
pairs of an index and a fraction strictly below the value are recursively enumerable. -/
theorem isLowerSemicomputable_iff_rePred :
    IsLowerSemicomputable x ↔
      REPred fun p : ι × ℕ × ℕ ↦ ofFracCode (some p.2) < x p.1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine rePred_iff_exists_computable₂.2
      ⟨fun p n ↦ blt (some p.2) (c p.1 n), ?_, fun p ↦ ?_⟩
    · exact primrec₂_blt.to_comp.comp
        (Computable.option_some.comp (Computable.snd.comp Computable.fst))
        (hc.comp (Computable.fst.comp Computable.fst) Computable.snd)
    · simp only [blt_iff, h, lt_iSup_iff]
  · intro hS
    obtain ⟨f, hf, hfS⟩ := rePred_iff_exists_computable₂.1 hS
    refine ⟨fun i n ↦ bif f (i, n.unpair.1.unpair) n.unpair.2 then some n.unpair.1.unpair
      else ofNat 0, ?_, fun i ↦ le_antisymm (le_of_forall_lt fun y hy ↦ ?_) (iSup_le fun n ↦ ?_)⟩
    · have hu : Computable fun p : ι × ℕ ↦ p.2.unpair.1.unpair :=
        Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      exact Computable.cond
        (hf.comp (Computable.fst.pair hu)
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
        (Computable.option_some.comp hu) (Computable.const _)
    · obtain ⟨p, hyp, hpx⟩ := exists_ofFracCode_some_btwn hy
      obtain ⟨n, hn⟩ := (hfS (i, p)).1 hpx
      refine hyp.trans_le (le_iSup_of_le (Nat.pair (Nat.pair p.1 p.2) n) ?_)
      simp [Nat.unpair_pair, hn]
    · cases hb : f (i, n.unpair.1.unpair) n.unpair.2
      · simp [hb]
      · simpa [hb] using ((hfS (i, n.unpair.1.unpair)).2 ⟨_, hb⟩).le

/-- **The recursively enumerable cut from above**: a family is upper semicomputable exactly
when the pairs of an index and a fraction strictly above the value are recursively
enumerable. -/
theorem isUpperSemicomputable_iff_rePred :
    IsUpperSemicomputable x ↔
      REPred fun p : ι × ℕ × ℕ ↦ x p.1 < ofFracCode (some p.2) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine rePred_iff_exists_computable₂.2
      ⟨fun p n ↦ blt (c p.1 n) (some p.2), ?_, fun p ↦ ?_⟩
    · exact primrec₂_blt.to_comp.comp
        (hc.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp (Computable.snd.comp Computable.fst))
    · simp only [blt_iff, h, iInf_lt_iff]
  · intro hS
    obtain ⟨f, hf, hfS⟩ := rePred_iff_exists_computable₂.1 hS
    refine ⟨fun i n ↦ bif f (i, n.unpair.1.unpair) n.unpair.2 then some n.unpair.1.unpair
      else none, ?_, fun i ↦ le_antisymm (le_iInf fun n ↦ ?_) (le_of_forall_gt fun y hy ↦ ?_)⟩
    · have hu : Computable fun p : ι × ℕ ↦ p.2.unpair.1.unpair :=
        Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      exact Computable.cond
        (hf.comp (Computable.fst.pair hu)
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
        (Computable.option_some.comp hu) (Computable.const _)
    · cases hb : f (i, n.unpair.1.unpair) n.unpair.2
      · simp [hb]
      · simpa [hb] using ((hfS (i, n.unpair.1.unpair)).2 ⟨_, hb⟩).le
    · obtain ⟨p, hxp, hpy⟩ := exists_ofFracCode_some_btwn hy
      obtain ⟨n, hn⟩ := (hfS (i, p)).1 hxp
      refine (iInf_le_of_le (Nat.pair (Nat.pair p.1 p.2) n) ?_).trans_lt hpy
      simp [Nat.unpair_pair, hn]

end ENNReal
