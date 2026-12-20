/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The Stokes velocity map has a kernel on the ambient space of forces.
We use the closure of its image in a closed invariant sector as the space
of the pencil. No identification of a Helmholtz projection is needed. -/

noncomputable section
namespace Pipeflow.Modal
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- All members of all chains of the linear pencil I − T − zH. -/
def chainVectors (T H : E →L[ℂ] E) : Set E :=
  {x | ∃ (z : ℂ) (v : ℕ → E) (m : ℕ), v 0 ≠ 0 ∧
    v 0 - T (v 0) = z • H (v 0) ∧
    (∀ k < m, v (k+1) - T (v (k+1)) - z • H (v (k+1)) = H (v k)) ∧ v m = x}

/-- For a self-adjoint compact operator, finite exponent of convergence
of the singular values, expressed using orthonormal lists of eigenvectors. -/
def finiteOrder (H : E →L[ℂ] E) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ v : ℕ → E, Orthonormal ℂ v →
    (∀ i, ∃ z : ℂ, H (v i) = z • v i) → Summable (fun i => ‖H (v i)‖ ^ p)

variable [CompleteSpace E]

/-- The final theorem uses Gohberg and Kreĭn V §8, Theorem 8.2 via
`keldyshBook`. An alternative reference is Demkowicz, *Lecture Notes on
Non-Self Adjoint Operators and Related Topics*, Theorem 5.6. Completeness is written as
triviality of the orthogonal complement of the set of all chain vectors.
The restricted Stokes map has finite order with p = 2. -/
theorem pencil
    (keldysh : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X] (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → finiteOrder H →
      ∀ x, (∀ y ∈ chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0)
    (S B : E →L[ℂ] E) (M : Submodule ℂ E) (hc : IsClosed (M : Set E))
    (symm : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ)
    (compact : IsCompactOperator S)
    (hs : ∀ v : ℕ → E, Orthonormal ℂ v → Summable (fun i => ‖S (v i)‖ ^ 2))
    (sinv : ∀ x ∈ M, S x ∈ M) (binv : ∀ x ∈ M, B x ∈ M)
    (nonzero : ∃ f ∈ M, S f ≠ 0) :
    ∃ (z : ℂ) (x : E), x ∈ M ∧ x ≠ 0 ∧ x = S (B x + z • x) := by
  let Y := M.map S.toLinearMap
  let X := Y.topologicalClosure
  have hX : IsClosed (X : Set E) := Y.isClosed_topologicalClosure
  haveI : CompleteSpace X := completeSpace_coe_iff_isComplete.mpr hX.isComplete
  have xm : X ≤ M := by
    apply Y.topologicalClosure_minimal _ hc
    rintro _ ⟨x, hx, rfl⟩
    exact sinv x hx
  have range : ∀ x ∈ M, S x ∈ X := fun x hx => Y.le_topologicalClosure ⟨x, hx, rfl⟩
  have hsx : ∀ x : X, S x ∈ X := fun x => range _ (xm x.property)
  have htx : ∀ x : X, S (B x) ∈ X := fun x => range _ (binv _ (xm x.property))
  let H := (S.comp X.subtypeL).codRestrict X hsx
  let T := (S.comp (B.comp X.subtypeL)).codRestrict X htx
  have hH : IsCompactOperator H := (compact.comp_clm X.subtypeL).codRestrict hsx hX
  have hT : IsCompactOperator T :=
    (compact.comp_clm (B.comp X.subtypeL)).codRestrict htx hX
  have hinj : Function.Injective H := by
    refine (injective_iff_map_eq_zero H).mpr ?_
    intro x hx
    have zero : S x = 0 := congrArg (fun t : X => (t : E)) hx
    have orth : (X : Set E) ⊆ {y | ⟪(x : E), y⟫_ℂ = 0} := by
      apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      rintro _ ⟨y, _, rfl⟩
      change ⟪(x : E), S y⟫_ℂ = 0
      rw [← symm, zero, inner_zero_left]
    exact Subtype.ext (inner_self_eq_zero.mp (orth x.property))
  have order : finiteOrder (E := ↥X) H := by
    refine ⟨2, by decide, fun v hv _ => ?_⟩
    exact hs _ (hv.comp_linearIsometry X.subtypeₗᵢ)
  have complete := keldysh X T H hT hH hinj (fun x y => symm x y) order
  obtain ⟨f, hf, hf'⟩ := nonzero
  let w : X := ⟨S f, range f hf⟩
  have exists_chain : (chainVectors T H).Nonempty := by
    by_contra hempty
    have hw := complete w fun y hy => False.elim (hempty ⟨y, hy⟩)
    exact hf' (congrArg (fun t : X => (t : E)) hw)
  obtain ⟨_, z, v, _, hne, heq, _, _⟩ := exists_chain
  refine ⟨z, v 0, xm (v 0).property, fun h => hne (Subtype.ext h), ?_⟩
  have eq : (v 0 : E) - S (B (v 0)) = z • S (v 0) :=
    congrArg (fun t : X => (t : E)) heq
  rw [map_add, map_smul, add_comm, ← eq, sub_add_cancel]

end Pipeflow.Modal
