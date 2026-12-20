/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesSolve
import Pipeflow.PipeStokesSpaces
import Pipeflow.PipeStokesUniform

/-! # The shifted Dirichlet Stokes problem on both pipes -/

noncomputable section
namespace Pipeflow
open MeasureTheory Set Stokes
open scoped InnerProductSpace ContDiff

/-- The four inputs are the following general textbook results. The
Sobolev spaces are written in terms of fields and their distributional
derivatives. Closure is in the product of their L² spaces. We use the
complex Hilbert space convention, with conjugation in the first slot.

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
  Equations*, Proposition 9.18 (iii) ⇔ (i), p = 2, componentwise.
* H. Sohr, *The Navier-Stokes Equations. An Elementary Functional Analytic
  Approach*, Lemma II.2.5.1 (2.5.3) and Theorem III.2.1.1 (a),(d),
  including (2.1.8), viscosity one. We use the forward domain inclusion
  and the projected Laplacian identity. The local pressure in the
  Helmholtz decomposition is essential on unbounded domains.
* M. E. Taylor, *Partial Differential Equations I. Basic Theory*, 2nd ed.,
  Ch. 4 §5 (5.1), k = 1. On a smooth compact domain the H¹ functions
  supported in its closure are the zero extensions of H¹₀ functions.
* M. E. Taylor, *Partial Differential Equations III. Nonlinear Equations*,
  2nd ed., Ch. 17 §5 Lemma 5.1, (5.7), (5.11)–(5.13), Proposition 5.2
  and (5.14). The positive self-adjoint Stokes operator on the orthogonal
  complement of H¹ gradients has domain H² ∩ W¹ and acts by the projected
  negative Laplacian. We use only the forward inclusion.

For the compact manifold results we write arbitrary smooth domains
in the flat quotient ℝ² × (ℝ / Lℤ) in covering coordinates. Invariance
under the deck translation and a transverse bound describe the lift
of a relatively compact domain. All test functions are periodic, and
all L² integrals use a single fundamental cell. In both Stokes results
the form space W¹ is written as the H¹ closure of divergence-free
smooth fields supported in the interior. Self-adjointness is equality
of the operator graph and its adjoint graph. -/
theorem pipeStokes
    (brezis : ∀ Ω : Set Point, IsOpen Ω → boundaryClass 1 Ω →
      ∀ (u : fields .infinite Ω) (d : Fin 3 → fields .infinite Ω),
        (∀ i, weak .infinite Ω True i u (d i)) ↔
          (u,d) ∈ closure (jets .infinite Ω (volume.restrict Ω)))
    (sohr : ∀ Ω : Set Point, IsOpen Ω → IsConnected Ω → Ω ≠ univ → uniformC2 Ω →
      ∃ H : Submodule ℂ (fields .infinite Ω), IsClosed (H : Set (fields .infinite Ω)) ∧
        (∀ g, g ∈ Hᗮ ↔ localPotential Ω g) ∧
        ∃ A : Submodule ℂ (H × H),
          (∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ) ∧
          (∀ g, (0,g) ∈ A → g = 0) ∧
          (∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re) ∧
          ∀ u g, (u,g) ∈ A →
            ∃ (d : Fin 3 → fields .infinite Ω) (dd : Fin 3 → Fin 3 → fields .infinite Ω),
              (u.val,d) ∈ closure (divFreeJets .infinite Ω (volume.restrict Ω)) ∧
              (∀ i j, weak .infinite Ω False j (d i) (dd i j)) ∧
              ∀ v : H, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ)
    (taylorI : ∀ (L : ℝ) (hL : 0 < L) (Ω : Set Point),
      IsOpen Ω → IsConnected Ω → boundaryClass ∞ Ω →
      (∀ x, x + Pi.single 2 L ∈ Ω ↔ x ∈ Ω) →
      (∃ C : ℝ, ∀ x ∈ Ω, |x 0| ≤ C ∧ |x 1| ≤ C) →
      ∀ (u : fields (.periodic L hL) Ω) (d : Fin 3 → fields (.periodic L hL) Ω),
        (∀ i, weak (.periodic L hL) Ω True i u (d i)) ↔
          (u,d) ∈ closure (jets (.periodic L hL) Ω (volume.restrict (zone (.periodic L hL) Ω))))
    (taylorIII : ∀ (L : ℝ) (hL : 0 < L) (Ω : Set Point),
      IsOpen Ω → IsConnected Ω → boundaryClass ∞ Ω →
      (∀ x, x + Pi.single 2 L ∈ Ω ↔ x ∈ Ω) →
      (∃ C : ℝ, ∀ x ∈ Ω, |x 0| ≤ C ∧ |x 1| ≤ C) →
      ∀ H : Submodule ℂ (fields (.periodic L hL) Ω),
        (∀ u, u ∈ H ↔ ∀ g, potential (.periodic L hL) Ω g → ⟪g,u⟫_ℂ = 0) →
        ∃ A : Submodule ℂ (H × H),
          (∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ) ∧
          (∀ g, (0,g) ∈ A → g = 0) ∧
          (∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re) ∧
          ∀ u g, (u,g) ∈ A →
            ∃ (d : Fin 3 → fields (.periodic L hL) Ω)
              (dd : Fin 3 → Fin 3 → fields (.periodic L hL) Ω),
              (u.val,d) ∈ closure (divFreeJets (.periodic L hL) Ω
                (volume.restrict (zone (.periodic L hL) Ω))) ∧
              (∀ i j, weak (.periodic L hL) Ω False j (d i) (dd i j)) ∧
              ∀ v : H, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ) :
    ∀ R : ℝ, 0 < R → ∀ P, ∃ τ : ℝ, 16*(R+1) ≤ τ ∧
      ∃ (K : solenoidalSpace P →L[ℂ] solenoidalSpace P)
        (D : solenoidalSpace P →L[ℂ] Velocity P), Function.Injective K ∧
        (∀ f, τ * ‖K f‖^2 + ‖D f‖^2/R ≤ (inner ℂ (K f) f).re) ∧
        ∀ (u : solenoidalSpace P) (v : Velocity P) (f : solenoidalSpace P),
        (∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
          (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
          d 2 = v ∧ (τ : ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)) ↔
            K f = u ∧ D f = v := by
  intro R hr P
  suffices hh :
      (∀ (u : Velocity P) (d : Fin 3 → Velocity P),
        (∀ i, WeakD True i u (d i)) ↔ (u,d) ∈ closure (jets P pipe P.μ)) ∧
      ∃ A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P),
        (∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ) ∧
        (∀ g, (0,g) ∈ A → g = 0) ∧
        (∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re) ∧
        ∀ u g, (u,g) ∈ A → ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
          (u.val,d) ∈ closure (divFreeJets P pipe P.μ) ∧
          (∀ i j, WeakD False j (d i) (dd i j)) ∧
          ∀ v : solenoidalSpace P, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ by
    obtain ⟨hz,A,ha,h0,hp,hreg⟩ := hh
    refine Stokes.solve P A ha h0 hp ?_ ?_ hr
    · intro u g hg
      obtain ⟨d,dd,hd,he,hf⟩ := hreg _ _ hg
      exact ⟨d,dd,(hz _ _).mpr (closure_mono inter_subset_left hd),he,hf⟩
    · intro u v a b da db hu _ _ hd
      exact green ((hz _ _).mp hu) hd
  cases P with
  | infinite =>
    obtain ⟨H,hc,he,hA⟩ := sohr pipe pipeOpen pipeConnected pipeProper pipeUniform
    have hh : H = solenoidalSpace .infinite := identify H hc he
    subst H
    exact ⟨brezis pipe pipeOpen (pipeBoundary 1 (by simp)),hA⟩
  | periodic L hL =>
    have hb := pipeBoundary ∞ le_rfl
    exact ⟨taylorI L hL pipe pipeOpen pipeConnected hb (pipePeriod L) pipeBounded,
      taylorIII L hL pipe pipeOpen pipeConnected hb (pipePeriod L) pipeBounded
        (solenoidalSpace (.periodic L hL)) (fun _ => Iff.rfl)⟩

#print axioms pipeStokes

end Pipeflow
