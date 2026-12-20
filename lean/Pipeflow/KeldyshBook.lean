/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistence
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Symmetric

namespace Pipeflow
open Modal
open scoped InnerProductSpace

/-- The input is M. V. Keldysh's theorem in I. Ts. Gohberg and M. G. Kreĭn,
*Introduction to the Theory of Linear Nonselfadjoint Operators in Hilbert Space*,
Russian edition (Nauka, 1965), Ch. V, §8, Theorem 8.2, p. 318. Equations
(8.7) and (8.8) give the pencil and the recurrence in `chainVectors`.
Completeness means that only zero is orthogonal to all these vectors.
For H, “complete” means injective (§7, p. 309, footnote). Finite order
(§8, p. 314) means summability of some positive power of the singular
values. For compact self-adjoint H these are the absolute eigenvalues
with multiplicity, as in `finiteOrder`. One can increase the power to
an integer since the singular values tend to zero.

The book assumes separability in Ch. I, §1, p. 15. Here the range of H
is dense and is a countable union of sets with compact closure. -/
theorem keldyshBook
    (h : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X], TopologicalSpace.SeparableSpace X →
      ∀ (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → finiteOrder H →
      ∀ x, (∀ y ∈ chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0) :
    ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X] (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → finiteOrder H →
      ∀ x, (∀ y ∈ chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0 := by
  intro X _ _ _ T H hT hH hi hs ho
  have symm : H.toLinearMap.IsSymmetric := hs
  have hd : Dense (LinearMap.range H.toLinearMap : Set X) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      symm.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hi
  have sep : TopologicalSpace.SeparableSpace X := by
    apply hd.isSeparable_iff.mp
    change TopologicalSpace.IsSeparable (Set.range H.toLinearMap)
    rw [← Set.image_univ, ← Metric.iUnion_closedBall_nat (0 : X), Set.image_iUnion,
      TopologicalSpace.isSeparable_iUnion]
    intro n
    exact TopologicalSpace.isSeparable_closure.mp
      (IsCompactOperator.isCompact_closure_image_closedBall (f := H.toLinearMap) hH n).isSeparable
  exact h X sep T H hT hH hi hs ho

#print axioms keldyshBook

end Pipeflow
