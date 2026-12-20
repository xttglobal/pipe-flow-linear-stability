/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialSimultaneous
import Pipeflow.FourierPipeDrift

/-! # The disc coordinates commute with the axial transform -/

namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex
open scoped InnerProductSpace ComplexConjugate

private lemma coord_pair (i : Fin 2) (v w : DiscScalar) :
    ⟪coord i v, w⟫_ℂ = ⟪v, coord i w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coord_ae i v, coord_ae i w] with x hv hw
  rw [hv, hw, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

theorem transfer_coord
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    (U : Lp ℂ 2 (timeMeasure P) →ₗᵢ[ℂ] Lp ℂ 2 (axialMeasure P))
    (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
    (hs : ∀ p f, coeff p (S f) = U (coeff p (J f)))
    (i : Fin 2) (f g : PipeScalar P) (hg : ∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x) :
    ∀ᵐ a ∂axialMeasure P, S g a = coord i (S f a) := by
  letI := discFinite
  have h0 : ∀ᵐ t ∂timeMeasure P, J g t = coord i (J f t) := by
    have hp := Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae hg)
    filter_upwards [hp,hJ g,hJ f] with t ht ha hb
    apply Lp.ext
    filter_upwards [ht,ha,hb,coord_ae i (J f t)] with x hx h1 h2 h3
    rw [h3,h1,h2]
    fin_cases i <;> exact hx
  have hall (p : DiscScalar) : coeff p (J g) = coeff (coord i p) (J f) := by
    apply Lp.ext
    filter_upwards [h0,coeff_ae p (J g),coeff_ae (coord i p) (J f)] with t ht h1 h2
    rw [h1,h2,coord_pair,ht]
  suffices hn : ∀ᵐ a ∂axialMeasure P, S g a - coord i (S f a) = 0 from
    hn.mono fun _ h => sub_eq_zero.mp h
  apply simultaneous_test
  intro φ hd _ _
  obtain ⟨p,hp⟩ := test_vector hd.continuous
  have he : coeff p (S g) = coeff (coord i p) (S f) := by rw [hs,hs,hall]
  filter_upwards [coeff_ae p (S g),coeff_ae (coord i p) (S f)] with a h1 h2
  rw [← inner_test hp,inner_sub_right, ← coord_pair, ← h1, ← h2, he, sub_self]

end Pipeflow.FourierPipe
