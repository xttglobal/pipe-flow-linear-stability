/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistEigen
import Pipeflow.ModalExistEmbedding
import Pipeflow.ModalExistGreen
import Pipeflow.ModalExistRange

noncomputable section
namespace Pipeflow
open MeasureTheory Modal
open scoped InnerProductSpace

/-- Auxiliary conditional existence result using Farwig–Ri and Demkowicz.
For the proof used in the final theorem see `sectorExistence` in SectorStokes.
This alternative argument has four inputs.

* R. Farwig and Ri Myong-Hwan, *Stokes Resolvent Systems in an Infinite
  Cylinder*, Lemma 3.2(ii) and Theorem 3.4, (3.10). We use the L² statement
  of the parameter-dependent Stokes theorem on bounded C¹,¹ planar domains
  for zero divergence, real λ ≥ 1, and arbitrary real ξ. The pressure class
  at ξ = 0 is represented by its mean-zero element. H¹₀ is expressed by
  zero extension, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial
  Differential Equations*, Proposition 9.18, (i) ⇔ (iii).
* H. Brezis, same work, Corollary 9.8, W¹ᵖ density on C¹ domains for p = 2.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem
  6.61 (Maurin), m = 0, k = 2, in the Hilbert-Schmidt ideal formulation
  of M. Reed and B. Simon, *Methods of Modern Mathematical Physics I*,
  Theorem VI.22(a),(e).
* L. F. Demkowicz, *Lecture Notes on Non-Self Adjoint Operators and
  Related Topics*, Theorem 5.6 (second Keldysh theorem), with the injective
  coefficient H of the pencil in §5.

All four are stated before any pipe parameters are fixed. In particular,
angular invariance, symmetry and nonzero range on each sector are proved
for the actual disc problem. -/
theorem modalExistence
    (farwig : ∀ Ω : Set DiscPoint, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      cOneOne Ω → ∃ K : ℝ, ∀ b : ℝ, 1 ≤ b → ∀ (a : ℝ) (f : Fields Ω 3),
      ∃ (u : Fields Ω 3) (p : Scalar Ω),
        stokes (partialOn Ω) (fun q => ∫ x, 1 * q x ∂volume.restrict Ω) b a f u p ∧
        ‖u‖ ≤ K * ‖f‖ ∧ (∀ j, u j ∈ h2Ball Ω (K * ‖f‖)) ∧
        ∀ v q, stokes (partialOn Ω) (fun w => ∫ x, 1 * w x ∂volume.restrict Ω) b a f v q →
          v = u ∧ q = p)
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω))
    (maurin : ∀ {d : ℕ}, 0 < d → d < 4 → ∀ Ω : Set (Fin d → ℝ),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → cone Ω →
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (A : X →L[ℂ] Scalar Ω), (∃ K : ℝ, ∀ x, A x ∈ h2Ball Ω (K * ‖x‖)) →
      IsCompactOperator A ∧ ∀ v : ℕ → X, Orthonormal ℂ v → Summable (fun i => ‖A (v i)‖ ^ 2))
    (keldysh : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X] (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → finiteOrder H →
      ∀ x, (∀ y ∈ chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0) :
    ∀ R : ℝ, 0 < R → ∀ a n, ∃ s, Eigen R a n s := by
  intro R hR a n
  obtain ⟨K, h⟩ := farwig unitDisc discOpen discConnected discBounded discRegular
  have solve : ∀ (a : ℝ) (f : Vel), ∃ (u : Vel) (p : DiscScalar),
      stokes DiscD (test (fun _ => 1)) 1 a f u p ∧
      ‖u‖ ≤ K * ‖f‖ ∧ (∀ j, u j ∈ h2Ball unitDisc (K * ‖f‖)) ∧
      ∀ v q, stokes DiscD (test (fun _ => 1)) 1 a f v q → v = u ∧ q = p :=
    h 1 le_rfl
  choose U P hU using solve a
  have symm (f g : Vel) : ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ :=
    stokes_symm (green density) (hU f).1 (hU g).1
  obtain ⟨S, hS⟩ := continuous_solution U symm K (fun f => (hU f).2.1)
  have hs (f : Vel) : stokes DiscD (test (fun _ => 1)) 1 a f (S f) (P f) :=
    (hS f).symm ▸ (hU f).1
  have hu (f u : Vel) (p : DiscScalar) (ht : stokes DiscD (test (fun _ => 1)) 1 a f u p) :
      u = S f ∧ p = P f := by
    rw [hS]
    exact (hU f).2.2.2 u p ht
  have hz : ∀ p q, stokes DiscD (test (fun _ => 1)) 1 0 0 0 p →
      stokes DiscD (test (fun _ => 1)) 1 0 0 0 q → p = q := by
    obtain ⟨v, r, _, _, _, unique⟩ := solve 0 0
    exact fun p q hp hq => (unique _ p hp).2.trans (unique _ q hq).2.symm
  have hm := stokes_sector n S P hs hu
  obtain ⟨hc, hh⟩ := disc_embedding maurin S K (fun f j => by
    rw [hS]
    exact (hU f).2.2.1 j)
  obtain ⟨z, u, hmode, hne, he⟩ := pencil keldysh S (force R a) (sector n) (sectorClosed n)
    (fun f g => by rw [hS, hS]; exact symm f g) hc hh (fun f hf => (hm f hf).1)
    (force_sector R a n) (nontrivial_range n S P hs hz)
  let f := force R a u + z • u
  have hf : f ∈ sector n := (sector n).add_mem (force_sector R a n u hmode)
    ((sector n).smul_mem z hmode)
  have hsol := hs f
  change u = S f at he
  rw [← he] at hsol
  exact ⟨_, eigen_of_stokes hR hmode hne (hm f hf).2 hsol⟩

#print axioms modalExistence

end Pipeflow
