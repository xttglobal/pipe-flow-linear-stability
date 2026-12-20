/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Identify the weak derivatives on the open disc and retain the boundary tests. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set Complex
open scoped ContDiff

variable {f φ : DiscPoint → ℂ} {i : Fin 2} {u v : DiscScalar} {wall : Prop}

private theorem ibp (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (hk : tsupport φ ⊆ unitDisc) (i : Fin 2) :
    (∫ x, φ x * D i f x ∂discMeasure) = -∫ x, D i φ x * f x ∂discMeasure := by
  have h₁ : ∀ x, x ∉ unitDisc → φ x * D i f x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hk x) hx), zero_mul]
  have h₂ : ∀ x, x ∉ unitDisc → D i φ x * f x = 0 := by
    intro x hx
    simp [D, fderiv_of_notMem_tsupport ℝ (mt (@hk x) hx)]
  unfold discMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  have kd : HasCompactSupport (D i φ) := k.fderiv_apply ℝ _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := φ) (g := f)
    (v := Pi.single i 1)
    (((smooth_D hφ i).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (kd.mul_right (f' := f)))
    ((hφ.continuous.mul (smooth_D hf i).continuous).integrable_of_hasCompactSupport
      (k.mul_right (f' := D i f)))
    ((hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (k.mul_right (f' := f)))
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)

/-- A smooth representative has precisely the distributional derivatives in the data. -/
theorem identify_D (h : DiscD wall i u v) (hf : ContDiff ℝ ∞ f)
    (he : f =ᵐ[discMeasure] u) : D i f =ᵐ[discMeasure] v := by
  letI : IsLocallyFiniteMeasure discMeasure := by unfold discMeasure; infer_instance
  have hi := (smooth_D hf i).continuous.locallyIntegrable (μ := discMeasure)
  have hv := (Lp.memLp v).locallyIntegrable (by norm_num)
  have hh : ∀ᵐ x ∂discMeasure, x ∈ unitDisc → (D i f - ⇑v) x = 0 := by
    apply disc_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.sub hv).locallyIntegrableOn _)
    intro ψ hψ k hk
    have hφ : ContDiff ℝ ∞ (ofReal ∘ ψ) := ofRealCLM.contDiff.comp hψ
    have kφ := k.comp_left ofReal_zero
    have hkφ := (tsupport_comp_subset ofReal_zero ψ).trans hk
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hi.integrable_smul_left_of_hasCompactSupport hψ.continuous k)
      (hv.integrable_smul_left_of_hasCompactSupport hψ.continuous k), sub_eq_zero]
    simp only [Complex.real_smul]
    change (∫ x, (ofReal ∘ ψ) x * D i f x ∂discMeasure) =
      ∫ x, (ofReal ∘ ψ) x * v x ∂discMeasure
    rw [ibp hf hφ kφ hkφ, h _ hφ kφ (Or.inr hkφ)]
    congr 1
    exact integral_congr_ae (he.mono fun x hx => congrArg (D i (ofReal ∘ ψ) x * ·) hx)
  filter_upwards [ae_restrict_mem disc_open.measurableSet, hh] with x hx heq
  exact sub_eq_zero.mp (heq hx)

/-- The extra tests in the zero-extension definition allow an arbitrary boundary value
of the test function. They annihilate the integral of the product derivative. -/
theorem boundary_test (h : DiscD True i u v) (hf : ContDiff ℝ ∞ f)
    (he : f =ᵐ[discMeasure] u) (hφ : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    (∫ x, D i (fun y => φ y * f y) x ∂discMeasure) = 0 := by
  letI : IsLocallyFiniteMeasure discMeasure := by unfold discMeasure; infer_instance
  have hd := identify_D h hf he
  have hm : D i (fun y => φ y * f y) = fun x => φ x * D i f x + D i φ x * f x := by
    funext x
    unfold D
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    simp [mul_comm]
  have kd : HasCompactSupport (D i φ) := k.fderiv_apply ℝ _
  have h₁ : Integrable (fun x => φ x * D i f x) discMeasure :=
    (hφ.continuous.mul (smooth_D hf i).continuous).integrable_of_hasCompactSupport
      (k.mul_right (f' := D i f))
  have h₂ : Integrable (fun x => D i φ x * f x) discMeasure :=
    ((smooth_D hφ i).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (kd.mul_right (f' := f))
  rw [hm]
  change (∫ x, φ x * D i f x + D i φ x * f x ∂discMeasure) = 0
  rw [integral_add h₁ h₂]
  rw [integral_congr_ae (show (fun x => φ x * D i f x) =ᵐ[discMeasure] fun x => φ x * v x
      from hd.mono fun x hx => congrArg (φ x * ·) hx),
    integral_congr_ae (show (fun x => D i φ x * f x) =ᵐ[discMeasure] fun x => D i φ x * u x
      from he.mono fun x hx => congrArg (D i φ x * ·) hx), h _ hφ k (Or.inl trivial)]
  exact neg_add_cancel _

end Pipeflow.RegularCart
