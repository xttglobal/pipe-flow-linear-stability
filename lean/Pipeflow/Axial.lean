/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialLift
import Pipeflow.AxialFubini
import Pipeflow.AxialTensor
import Pipeflow.FourierPipe

/-! # The partial Fourier transform for both pipe geometries -/

namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex

/-- It suffices to diagonalize the weak derivative for scalar functions of one variable. -/
theorem axialReduction
    (transform : ∀ (P : Pipe),
    ∃ U : Lp ℂ 2 (timeMeasure P) →ₗᵢ[ℂ] Lp ℂ 2 (axialMeasure P),
      ∀ f g : Lp ℂ 2 (timeMeasure P), (∀ η, timeTest P η → (∫ t, η t * g t ∂timeMeasure P) =
        -∫ t, deriv η t * f t ∂timeMeasure P) →
        ∀ᵐ a ∂axialMeasure P, U g a = (Complex.I * a) * U f a) :
    ∀ P, ∃ S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P),
      (∀ (w : Prop) (i : Fin 2) (f g : PipeScalar P), ScalarD w i.castSucc f g →
        ∀ᵐ a ∂axialMeasure P, DiscD w i (S f a) (S g a)) ∧
      (∀ f g : PipeScalar P, ScalarD False 2 f g →
        ∀ᵐ a ∂axialMeasure P, S g a = (I * a) • S f a) ∧
      (∀ (i : Fin 2) (f g : PipeScalar P), (∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x) →
        ∀ᵐ a ∂axialMeasure P, S g a = coord i (S f a)) := by
  intro P
  obtain ⟨J,hJ⟩ := axialFubini P
  obtain ⟨U,hU⟩ := transform P
  obtain ⟨S,hs⟩ := axialTensor U
  let A := S.comp J
  have he (p : DiscScalar) (f : PipeScalar P) : coeff p (A f) = U (coeff p (J f)) := hs p (J f)
  exact ⟨A, transfer_x J hJ (combine_mp P) U A he,
    transfer_z J hJ (combine_mp P) U A he hU, transfer_coord J hJ (combine_mp P) U A he⟩

end Pipeflow.FourierPipe
