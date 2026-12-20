/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialFourierLine
import Mathlib.Analysis.Fourier.AddCircle

/-! # Scalar Fourier transform in the axial coordinate -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Set Filter
open scoped ContDiff

section Periodic

variable {L : ℝ} (hL : 0 < L)

private def periodWave (L : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  fourier (-k) (t : AddCircle L)

private lemma smooth_wave (L : ℝ) (k : ℤ) : ContDiff ℝ ∞ (periodWave L k) := by
  unfold periodWave
  simp only [fourier_coe_apply, div_eq_mul_inv]
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

private lemma wave_integrable (f : Lp ℂ 2 (volume.restrict (Ico 0 L))) (k : ℤ) :
    Integrable (fun t => periodWave L k t * f t) (volume.restrict (Ico 0 L)) := by
  apply ((Lp.memLp f).integrable (by norm_num)).bdd_mul (c := 1)
    (smooth_wave L k).continuous.aestronglyMeasurable
  exact ae_of_all _ fun t => by rw [periodWave, fourier_apply, Circle.norm_coe]

private lemma wave_integral (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn hL f k =
      ((1 / L : ℝ) : ℂ) * ∫ t in Ico 0 L, periodWave L k t * f t := by
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hL.le,
    restrict_Ico_eq_restrict_Ioc]
  simp only [fourier_coe_apply, sub_zero, smul_eq_mul, Complex.real_smul, periodWave]

/-- Lift the Fourier coefficients from probability Haar measure to length measure. -/
private def periodCoeff (f : Lp ℂ 2 (volume.restrict (Ico 0 L))) (k : ℤ) : ℂ :=
  (Real.sqrt L : ℂ) * fourierCoeffOn hL f k

private lemma period_parseval (f : Lp ℂ 2 (volume.restrict (Ico 0 L))) :
    HasSum (fun k => ‖periodCoeff hL f k‖ ^ 2) (‖f‖ ^ 2) := by
  have hm : MemLp f 2 (volume.restrict (Ioc 0 L)) := by
    rw [← restrict_Ico_eq_restrict_Ioc]
    exact Lp.memLp f
  have hs := (hasSum_sq_fourierCoeffOn hL hm).mul_left L
  rw [intervalIntegral.integral_of_le hL.le, ← restrict_Ico_eq_restrict_Ioc, sub_zero,
    smul_eq_mul, mul_inv_cancel_left₀ hL.ne', lp_integral] at hs
  simpa only [periodCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hL.le] using hs

private lemma period_add (f g : Lp ℂ 2 (volume.restrict (Ico 0 L))) (k : ℤ) :
    periodCoeff hL (f + g) k = periodCoeff hL f k + periodCoeff hL g k := by
  have hadd : (∫ t in Ico 0 L, periodWave L k t * (f + g) t) =
      (∫ t in Ico 0 L, periodWave L k t * f t) + ∫ t in Ico 0 L, periodWave L k t * g t := by
    rw [← integral_add (wave_integrable f k) (wave_integrable g k)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with t ht
    rw [ht, Pi.add_apply, mul_add]
  simp only [periodCoeff, wave_integral, hadd, mul_add]

private lemma period_smul (c : ℂ) (f : Lp ℂ 2 (volume.restrict (Ico 0 L))) (k : ℤ) :
    periodCoeff hL (c • f) k = c * periodCoeff hL f k := by
  have he : (c • f : Lp ℂ 2 (volume.restrict (Ico 0 L))) =ᵐ[volume.restrict (Ioc 0 L)]
      c • (f : ℝ → ℂ) := by
    rw [← restrict_Ico_eq_restrict_Ioc]
    exact Lp.coeFn_smul c f
  rw [periodCoeff, periodCoeff, fourierCoeffOn_congr_ae hL he, fourierCoeffOn.const_smul,
    smul_eq_mul, mul_left_comm]

private lemma period_deriv (f g : Lp ℂ 2 (volume.restrict (Ico 0 L)))
    (hw : ∀ η, timeTest (.periodic L hL) η → (∫ t in Ico 0 L, η t * g t) =
      -∫ t in Ico 0 L, deriv η t * f t) (k : ℤ) :
    periodCoeff hL g k = (Complex.I * ((2 * Real.pi * k / L : ℝ) : ℂ)) *
      periodCoeff hL f k := by
  have hp : Function.Periodic (periodWave L k) L := by
    intro t
    rw [periodWave, periodWave, AddCircle.coe_add_period]
  have hs := hw _ ⟨smooth_wave L k, hp⟩
  have hd (t : ℝ) : deriv (periodWave L k) t * f t =
      (-2 * Real.pi * Complex.I * k / L) * (periodWave L k t * f t) := by
    rw [← mul_assoc]
    exact congrArg (· * f t) (hasDerivAt_fourier_neg L k t).deriv
  simp_rw [hd] at hs
  rw [integral_const_mul] at hs
  rw [periodCoeff, periodCoeff, wave_integral, wave_integral, hs]
  push_cast
  ring

private lemma periodFourier :
    ∃ U : Lp ℂ 2 (volume.restrict (Ico 0 L)) →ₗᵢ[ℂ] Lp ℂ 2 (axialMeasure (.periodic L hL)),
      ∀ f g : Lp ℂ 2 (volume.restrict (Ico 0 L)),
        (∀ η, timeTest (.periodic L hL) η → (∫ t in Ico 0 L, η t * g t) =
          -∫ t in Ico 0 L, deriv η t * f t) →
        ∀ᵐ a ∂axialMeasure (.periodic L hL), U g a = (Complex.I * a) * U f a := by
  let freq (k : ℤ) := 2 * Real.pi * k / L
  have hk : MeasurableEmbedding freq := by
    refine ⟨?_, measurable_of_countable _, fun s _ => (s.to_countable.image _).measurableSet⟩
    intro i j hij
    have he := mul_left_cancel₀ Real.two_pi_pos.ne' ((div_left_inj' hL.ne').mp hij)
    exact_mod_cast he
  let F (f : Lp ℂ 2 (volume.restrict (Ico 0 L))) (a : ℝ) := periodCoeff hL f (hk.invFun a)
  have he (f k) : F f (freq k) = periodCoeff hL f k := by
    unfold F
    rw [hk.leftInverse_invFun k]
  have hm (f) : Measurable (F f) :=
    (measurable_of_countable (periodCoeff hL f)).comp hk.measurable_invFun
  have hi (f) : Integrable (fun a => ‖F f a‖ ^ 2) (Measure.map freq Measure.count) ∧
      (∫ a, ‖F f a‖ ^ 2 ∂Measure.map freq Measure.count) = ‖f‖ ^ 2 := by
    rw [hk.integrable_map_iff, hk.integral_map]
    simp only [Function.comp_def, he]
    have hint : Integrable (fun k => ‖periodCoeff hL f k‖ ^ 2) Measure.count :=
      integrable_count_iff.mpr (period_parseval hL f).summable.norm
    refine ⟨hint, ?_⟩
    rw [integral_countable hint]
    simpa [Measure.real] using (period_parseval hL f).tsum_eq
  obtain ⟨U, hU⟩ := scalarIsometry F hm hi
    (fun f g => ae_of_all _ fun a => period_add hL f g (hk.invFun a))
    (fun c f => ae_of_all _ fun a => period_smul hL c f (hk.invFun a))
  refine ⟨U, ?_⟩
  intro f g hw
  change ∀ᵐ a ∂Measure.map freq Measure.count, U g a = (Complex.I * a) * U f a
  apply hk.ae_map_iff.mpr
  filter_upwards [hk.ae_map_iff.mp (hU g), hk.ae_map_iff.mp (hU f)] with k hg hf
  rw [hg, hf, he, he]
  exact period_deriv hL f g hw k

end Periodic

/-- The axial Fourier isometry takes the weak axial derivative to multiplication by i a. -/
theorem axialFourier (P : Pipe) :
    ∃ U : Lp ℂ 2 (timeMeasure P) →ₗᵢ[ℂ] Lp ℂ 2 (axialMeasure P),
      ∀ f g : Lp ℂ 2 (timeMeasure P), (∀ η, timeTest P η → (∫ t, η t * g t ∂timeMeasure P) =
        -∫ t, deriv η t * f t ∂timeMeasure P) →
        ∀ᵐ a ∂axialMeasure P, U g a = (Complex.I * a) * U f a := by
  cases P with
  | infinite => exact lineFourier
  | periodic L hL => exact periodFourier hL

end Pipeflow.FourierPipe
