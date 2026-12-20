/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialCoord
import Pipeflow.AxialTime
import Pipeflow.AxialTest

/-! # Distributional derivatives of the axial Fourier slices -/

namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex
open scoped InnerProductSpace

variable
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    (U : Lp ℂ 2 (timeMeasure P) →ₗᵢ[ℂ] Lp ℂ 2 (axialMeasure P))
    (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
    (hs : ∀ p f, coeff p (S f) = U (coeff p (J f)))

include hJ hm hs in
theorem transfer_x (w : Prop) (i : Fin 2) (f g : PipeScalar P)
    (h : ScalarD w i.castSucc f g) :
    ∀ᵐ a ∂axialMeasure P, DiscD w i (S f a) (S g a) := by
  apply simultaneous_derivative
  intro φ hd hk hw
  obtain ⟨p,hp⟩ := test_vector hd.continuous
  obtain ⟨q,hq⟩ := test_vector (dcont hd (Pi.single i 1))
  have h0 : coeff p (J g) = -coeff q (J f) := Time.detect
    (fun η hη => testX J hJ hm φ hd hk η hη p hp f g w i hw q hq h)
  have h1 : coeff p (S g) = -coeff q (S f) := by rw [hs,hs,h0,map_neg]
  filter_upwards [coeff_ae p (S g), coeff_ae q (S f),Lp.coeFn_neg (coeff q (S f))] with a ha hb hn
  rw [← inner_test hp,← inner_test hq,← ha,← hb,h1,hn]
  rfl

include hJ hm hs in
theorem transfer_z
    (hU : ∀ f g : Lp ℂ 2 (timeMeasure P), (∀ η, timeTest P η → (∫ t, η t * g t ∂timeMeasure P) =
        -∫ t, deriv η t * f t ∂timeMeasure P) →
        ∀ᵐ a ∂axialMeasure P, U g a = (Complex.I * a) * U f a)
    (f g : PipeScalar P) (h : ScalarD False 2 f g) :
    ∀ᵐ a ∂axialMeasure P, S g a = (I * a) • S f a := by
  suffices hn : ∀ᵐ a ∂axialMeasure P, S g a - (I * a) • S f a = 0 from
    hn.mono fun _ h => sub_eq_zero.mp h
  apply simultaneous_test
  intro φ hd hk hw
  obtain ⟨p,hp⟩ := test_vector hd.continuous
  have he := hU (coeff p (J f)) (coeff p (J g))
    (fun η hη => testZ J hJ hm φ hd hk η hη p hp f g hw h)
  rw [← hs,← hs] at he
  filter_upwards [coeff_ae p (S g),coeff_ae p (S f),he] with a ha hb hh
  rw [← inner_test hp,inner_sub_right,inner_smul_right,← ha,← hb,hh,sub_self]

end Pipeflow.FourierPipe
