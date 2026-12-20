/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistPencil
import Pipeflow.ModalExistDomain

noncomputable section
namespace Pipeflow.Modal

/-- A closed H² ball using the maximum of the L² norms of all partial
derivatives of orders zero, one and two. -/
def h2Ball {d : ℕ} (Ω : Set (Fin d → ℝ)) (r : ℝ) : Set (Scalar Ω) :=
  {f | ‖f‖ ≤ r ∧ ∃ g : Fin d → Scalar Ω, ∃ h : Fin d → Fin d → Scalar Ω,
    (∀ i, partialOn Ω False i f (g i) ∧ ‖g i‖ ≤ r) ∧
    ∀ i j, partialOn Ω False j (g i) (h i j) ∧ ‖h i j‖ ≤ r}

def includeComponent (i : Fin 3) : DiscScalar →L[ℂ] Vel :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => DiscScalar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin 3 => DiscScalar) i)

theorem include_apply (i j : Fin 3) (f : DiscScalar) :
    includeComponent i f j = if j = i then f else 0 := Pi.single_apply i f j

/-- R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed.,
Theorem 6.61 (Maurin), for H² → L², 2 > d/2. The Hilbert-Schmidt
property is written in operator ideal form, i.e. after precomposition
by an arbitrary bounded map into H². For the ideal and compactness
properties see M. Reed and B. Simon, *Methods of Modern Mathematical
Physics I*, Theorem VI.22(a),(e). We apply the scalar result separately
to each component. -/
theorem disc_embedding
    (maurin : ∀ {d : ℕ}, 0 < d → d < 4 → ∀ Ω : Set (Fin d → ℝ),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → cone Ω →
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (A : X →L[ℂ] Scalar Ω), (∃ K : ℝ, ∀ x, A x ∈ h2Ball Ω (K * ‖x‖)) →
      IsCompactOperator A ∧ ∀ v : ℕ → X, Orthonormal ℂ v → Summable (fun i => ‖A (v i)‖ ^ 2))
    (S : Vel →L[ℂ] Vel) (K : ℝ) (hS : ∀ x j, S x j ∈ h2Ball unitDisc (K * ‖x‖)) :
    IsCompactOperator S ∧ ∀ v : ℕ → Vel, Orthonormal ℂ v → Summable (fun i => ‖S (v i)‖ ^ 2) := by
  let A (j : Fin 3) := (atComp j).comp S
  have hj (j : Fin 3) : IsCompactOperator (A j) ∧
      ∀ v : ℕ → Vel, Orthonormal ℂ v → Summable (fun i => ‖A j (v i)‖ ^ 2) :=
    maurin (d := 2) (by decide) (by decide) unitDisc discOpen discConnected discBounded
      discCone Vel (A j) ⟨K, fun x => hS x j⟩
  constructor
  · let T (j : Fin 3) := includeComponent j ∘ A j
    have ht (j : Fin 3) : IsCompactOperator (T j) := (hj j).1.clm_comp (includeComponent j)
    have he : (⇑S) = T 0 + T 1 + T 2 := by
      funext x
      ext j : 1
      simp only [T, Pi.add_apply, PiLp.add_apply, Function.comp_apply, include_apply]
      fin_cases j <;> simp [A, atComp]
    rw [he]
    exact ((ht 0).add (ht 1)).add (ht 2)
  · intro v hv
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    exact (((hj 0).2 v hv).add ((hj 1).2 v hv)).add ((hj 2).2 v hv)

end Pipeflow.Modal
