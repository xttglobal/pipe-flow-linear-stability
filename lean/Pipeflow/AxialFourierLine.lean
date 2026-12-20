/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase
import Pipeflow.AxialFourierWeak
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The axial transform on the line uses angular frequency. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Filter
open scoped FourierTransform

/-- Realize measurable representatives satisfying Parseval as a linear isometry. -/
lemma scalarIsometry {μ ν : Measure ℝ} (F : Lp ℂ 2 μ → ℝ → ℂ)
    (hm : ∀ f, Measurable (F f))
    (hi : ∀ f, Integrable (fun x => ‖F f x‖ ^ 2) ν ∧
      (∫ x, ‖F f x‖ ^ 2 ∂ν) = ‖f‖ ^ 2)
    (ha : ∀ f g, F (f + g) =ᵐ[ν] F f + F g)
    (hs : ∀ (c : ℂ) f, F (c • f) =ᵐ[ν] c • F f) :
    ∃ U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ f, U f =ᵐ[ν] F f := by
  have h (f) : MemLp (F f) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (hm f).aestronglyMeasurable).mpr (hi f).1
  refine ⟨{ toFun := fun f => (h f).toLp (F f)
            map_add' := fun f g => ((h _).toLp_congr ((h f).add (h g)) (ha f g)).trans
              ((h f).toLp_add (h g))
            map_smul' := fun c f => ((h _).toLp_congr ((h f).const_smul c) (hs c f)).trans
              ((h f).toLp_const_smul c)
            norm_map' := fun f => ?_ }, fun f => (h f).coeFn_toLp⟩
  change ‖(h f).toLp (F f)‖ = ‖f‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← lp_integral, ← (hi f).2]
  apply integral_congr_ae
  filter_upwards [(h f).coeFn_toLp] with x hx using by rw [hx]

private lemma changeFrequency {d : ℝ} (hd : 0 < d) :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, U f =ᵐ[volume] fun a => ((Real.sqrt d)⁻¹ : ℝ) * f (d⁻¹ * a) := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hd.ne')
  apply scalarIsometry (fun f a => ((Real.sqrt d)⁻¹ : ℝ) * f (d⁻¹ * a))
  · intro f
    exact measurable_const.mul ((Lp.stronglyMeasurable f).measurable.comp hq.measurable)
  · intro f
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt hd.le]
    refine ⟨(hi.comp_mul_left' (inv_ne_zero hd.ne')).const_mul _, ?_⟩
    rw [integral_const_mul, Measure.integral_comp_inv_mul_left (fun a => ‖f a‖ ^ 2),
      abs_of_pos hd, smul_eq_mul, inv_mul_cancel_left₀ hd.ne', lp_integral]
  · intro f g
    filter_upwards [hq.ae (Lp.coeFn_add f g)] with a ha
    change (f + g) (d⁻¹ * a) = f (d⁻¹ * a) + g (d⁻¹ * a) at ha
    simp only [Pi.add_apply, ha, mul_add]
  · intro c f
    filter_upwards [hq.ae (Lp.coeFn_smul c f)] with a ha
    change (c • f) (d⁻¹ * a) = c * f (d⁻¹ * a) at ha
    simp only [Pi.smul_apply, smul_eq_mul, ha, mul_left_comm]

lemma lineFourier :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f g : Lp ℂ 2 (volume : Measure ℝ),
        (∀ η, timeTest .infinite η → (∫ t, η t * g t) = -∫ t, deriv η t * f t) →
        ∀ᵐ a, U g a = (Complex.I * a) * U f a := by
  obtain ⟨R, hR⟩ := changeFrequency Real.two_pi_pos
  let S := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry
  refine ⟨R.comp S, ?_⟩
  intro f g hw
  have hd := l2_weakDeriv_fourier (u := f) (d := g) (1 : ℝ) (by
    intro φ hφ hc
    simp only [fderiv_apply_one_eq_deriv]
    rw [hw φ ⟨hφ, hc⟩, neg_neg])
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero Real.two_pi_pos.ne')
  change ∀ᵐ a, R (𝓕 g) a = (Complex.I * a) * R (𝓕 f) a
  filter_upwards [hR (𝓕 g), hR (𝓕 f), hq.ae hd] with a hg hf ha
  simp only [smul_eq_mul] at ha
  rw [hg, hf, ha, Real.inner_apply, mul_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end Pipeflow.FourierPipe
