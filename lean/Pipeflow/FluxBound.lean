/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SecondFlux

/-! # Integration against real and imaginary parts of a complex flux -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

theorem Moment.le_flux {f g : ℝ → ℝ} {a b : ℝ} (hf : Moment f a) (hg : Moment g b)
    {F : ℝ → ℂ} (hc : Continuous F) (he : F 0 = F 1)
    (p : ℂ →L[ℝ] ℝ) (s : ℝ)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ v, EulerAt F v r ∧ f r ≤ g r + s*p v) :
    a ≤ b := by
  refine hf.le_by_flux hg (F := fun r => s*p (F r))
    (continuous_const.mul (p.continuous.comp hc)).continuousOn (by rw [he]) ?_
  intro r hr
  obtain ⟨v, ⟨d, h, rfl⟩, hb⟩ := hd r hr
  refine ⟨_, (p.hasFDerivAt.comp_hasDerivAt r h).const_mul s, ?_⟩
  rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_left_comm s] at hb
  exact hb

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

lemma waveProd_cont (hn : 1 ≤ n) (l : ℝ) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (waveProd n l f g) :=
  ((Complex.continuous_ofReal.pow 2).div
    (Complex.continuous_ofReal.comp (radialN_cont n l))
    (fun r => Complex.ofReal_ne_zero.mpr (radialN_pos hn l r).ne')).mul (hf.mul hg.star)

lemma secondFlux_ends (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W) :
    Continuous (secondFlux n l κ c Y Ω W) ∧
    secondFlux n l κ c Y Ω W 0 = secondFlux n l κ c Y Ω W 1 := by
  obtain ⟨hy, ho, hw, _, hw1, hd1, _⟩ := hm
  have h := hw.1.continuous
  have hr := ratio_cont hn hw l
  constructor
  · exact (((((ratio_cont hn hy l).add (ratio_cont hn ho l)).mul h.star).sub
      ((hy.1.continuous.add ho.1.continuous).mul hr.star)).sub
      ((waveV_smooth κ c).continuous.mul (hr.mul h.star))).sub
      (continuous_const.mul (waveProd_cont hn l h h))
  simp [secondFlux, shearP, waveProd, waveRatio, hw.zero hn, hw1, hw.euler.zero hn, hd1]

lemma gammaR_bounds (hn : 1 ≤ n) (l r : ℝ) :
    0 ≤ gammaR n l r ∧ gammaR n l r ≤ 1 :=
  ⟨div_nonneg (sq_nonneg _) (radialN_pos hn l r).le,
    (div_le_one (radialN_pos hn l r)).mpr
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

lemma mass_le_energy (hn : 1 ≤ n) (l : ℝ) (W : ℝ → ℂ) (hr : r ∈ Ioo (0:ℝ) 1) :
    radMass W r ≤ wEnergy n l W r :=
  (mul_le_of_le_one_left (sq_nonneg ‖W r‖) (pow_le_one₀ hr.1.le hr.2.le)).trans
    (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (radialN_pos hn l r).le))

lemma mixed_le (hn : 1 ≤ n) (l : ℝ) (Y Ω : ℝ → ℂ) (r : ℝ) :
    (n:ℝ) * ‖waveProd n l Y Ω r‖ ≤ Real.sqrt (radMass Y r * weighted n l Ω r) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, waveProd_norm hn, Real.sq_sqrt
    (mul_nonneg (weighted_nn hn _ _ _) (weighted_nn hn _ _ _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weightMul hn _ _ _) (weighted_nn hn _ _ _)

lemma shear_abs (hn : 1 ≤ n) (l : ℝ) (W : ℝ → ℂ) (hr : r ∈ Ioo (0:ℝ) 1) :
    2*(n:ℝ)*r^2*|(shearP n l W r).im| ≤ wEnergy n l W r := by
  have hN := radialN_pos hn l r
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)) ?_
  rw [shearP, waveRatio, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN, Complex.norm_conj]
  have h : r^2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have hN' : (n:ℝ)^2 ≤ radialN n l r :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*(n:ℝ)) h) (by positivity)) ?_
  rw [wEnergy]
  field_simp
  linarith only [sq_nonneg (‖euler W r‖-(n:ℝ)*‖W r‖),
    mul_le_mul_of_nonneg_right hN' (sq_nonneg ‖W r‖)]

#print axioms Moment.le_flux
#print axioms shear_abs
end Pipeflow
