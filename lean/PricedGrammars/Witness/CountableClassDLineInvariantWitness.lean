/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableClassDLineWitness
import PricedGrammars.Classical.NonnegKernel.DoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic

/-!
# The line with returns in class D: the invariant law of Kesten's kernel is unique

For the line with returns `R_i → ⟨R_{i+1}⟩ | ⟨R_0⟩ | ε` at `(pa, pa, 1 − 2pa)`
(`PricedGrammars.CountableSkeleton.ClassDLineWitness`), Kesten's kernel at the bounded Perron vector
`𝟙` and the radius `2pa` has the invariant law `𝔦(i) = 2^{−(i+1)}`
(`CountableSkeleton.ClassDLineWitness.transpose_kestenKernel_smul_invariantLaw`). This module shows
it is the only one: every vector of total mass one invariant under Kesten's kernel is `𝔦`, by
Doeblin's theorem applied to Kesten's kernel, which inherits the Doeblin condition of the mean
matrix at the hub `R_0`.

## Main results

* `CountableSkeleton.ClassDLineWitness.eq_invariantLaw_of_transpose_kestenKernel_smul_eq` —
  `0 < pa`, `2pa < 1`: an invariant vector of Kesten's kernel with total mass one is `𝔦`.

## Modeling decisions

* Vectors and kernels take values in `[0, ∞]`; "invariant" is `Kesᵀ μ = μ`.

## Scope

* Only the law `(pa, pa, 1 − 2pa)`, at which the ratio `Kes^n(i, i+n)/𝔦(i+n)` is computed.

## Tags

witness, class D, Kesten kernel, invariant law, Doeblin
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ClassDLineWitness

variable {pa : ℝ} {ha : 0 ≤ pa} {hab : pa + pa ≤ 1}

/-- **The invariant law of Kesten's kernel is unique**: for `0 < pa` and `2pa < 1`, a vector of
total mass one invariant under Kesten's kernel of the line with returns at `(pa, pa, 1 − 2pa)` is
the law `𝔦(i) = 2^{−(i+1)}`. -/
theorem eq_invariantLaw_of_transpose_kestenKernel_smul_eq (hpa : 0 < pa) (hlt : pa + pa < 1)
    {μ : ℕ → ℝ≥0∞}
    (hμ : (NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha ha hab).rows)
      (ENNReal.ofReal (pa + pa)) (fun _ => 1)).transpose • μ = μ) (h1 : ∑' i, μ i = 1) :
    μ = invariantLaw := by
  set P := unitPerronVector pa pa ha ha hab
  obtain ⟨n, c, 𝔡, hD⟩ := (isClassD_returnLineLaw (ha := ha) (hb := ha) (hab := hab) hpa hpa
    hlt).2.2.2.2
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel ENNReal.ofReal_ne_top hD
  exact hD'.eq_of_transpose_smul_eq (P.tsum_kestenKernel_of_isDoeblin ENNReal.ofReal_ne_top hD)
    hμ (transpose_kestenKernel_smul_invariantLaw hpa) (h1.trans tsum_invariantLaw.symm)
    (by rw [tsum_invariantLaw]; exact ENNReal.one_ne_top)

end ClassDLineWitness

end CountableSkeleton

end PricedGrammars

end
