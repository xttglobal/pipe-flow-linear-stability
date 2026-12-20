/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set
open scoped ContDiff ComplexConjugate

/-- Complete two squares, one for each component of the radial velocity. -/
private theorem axisShearSquares (x y : ℂ) {b c : ℝ} (hc : c ^ 2 ≤ b ^ 2) :
    2 * b * (x * conj y).re ≤ b ^ 2 * Complex.normSq y + 2 * Complex.normSq x +
      c * 2 * (y * conj x).im := by
  have h := mul_nonneg (sub_nonneg.mpr hc) (Complex.normSq_nonneg y)
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply] at h ⊢
  linarith only [h, sq_nonneg (2 * x.re - b * y.re + c * y.im),
    sq_nonneg (2 * x.im - b * y.im - c * y.re)]

/-- The divergence equation absorbs the axisymmetric shear into the axial
energy and a derivative with vanishing boundary terms. -/
theorem axisShear {a : ℝ} {u w : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, deriv u r + u r / r + Complex.I * a * w r = 0) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ F 0 = 0 ∧ F 1 = 0 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F r ∧
        2 * r^2 * (u r * conj (w r)).re ≤ |a| * r * Complex.normSq (w r) + deriv F r := by
  let U := fun t : ℝ => (t : ℂ) * u t
  have hU : Continuous U := Complex.continuous_ofReal.mul hu.continuous
  have dU (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt U (-Complex.I * (↑(r * a) : ℂ) * w r) r := by
    refine ((hasDerivAt_id' r).ofReal_comp.mul
      ((hu.differentiable (by simp)) r).hasDerivAt).congr_deriv ?_
    rw [Complex.ofReal_one, one_mul, Complex.ofReal_mul]
    calc
      _ = (r : ℂ) * (deriv u r + u r / r) := by
        rw [mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.1.ne'), add_comm]
      _ = _ := by rw [eq_neg_of_add_eq_zero_left (hd r hr)]; ring
  by_cases ha : a = 0
  · obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := U) (s := Ioo (0:ℝ) 1)
      (fun r hr => (dU r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by simp [(dU r hr).deriv, ha])
    have hi : EqOn U (fun _ => c) (Ioo (0:ℝ) 1) := fun _ hr => hc _ hr
    have hc0 := hi.closure hU continuous_const (x := 0)
      (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
    have hz : 0 = c := by simpa [U] using hc0
    refine ⟨fun _ => 0, continuousOn_const, rfl, rfl, fun r hr => ⟨differentiableAt_const _, ?_⟩⟩
    have hur : u r = 0 := (mul_eq_zero.mp ((hc r hr).trans hz.symm)).resolve_left
      (Complex.ofReal_ne_zero.mpr hr.1.ne')
    simp [hur, ha]
  let F := fun t : ℝ => (t ^ 2 - 1) * ‖U t‖ ^ 2 / |a|
  refine ⟨F, (((continuous_id.pow 2).sub continuous_const).mul (hU.norm.pow 2)).div_const
    |a| |>.continuousOn, by simp [F, U], by simp [F], ?_⟩
  intro r hr
  have dJ : HasDerivAt (fun t => ‖U t‖ ^ 2) (2 * (r * a) * (w r * conj (U r)).im) r := by
    refine (dU r hr).norm_sq.congr_deriv ?_
    rw [Complex.inner]
    simp only [mul_assoc, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.im_ofReal_mul,
      neg_neg]
  have ds : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have dF : HasDerivAt F ((2 * r * ‖U r‖ ^ 2 +
      (r ^ 2 - 1) * (2 * (r * a) * (w r * conj (U r)).im)) / |a|) r :=
    ((ds.sub_const 1).mul dJ).div_const |a|
  refine ⟨dF.differentiableAt, ?_⟩
  have hc : ((r ^ 2 - 1) * a) ^ 2 ≤ |a| ^ 2 := by
    have hs := (sq_le_one_iff₀ hr.1.le).mpr hr.2.le
    rw [mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr
      (abs_le.mpr ⟨by linarith [sq_nonneg r], by linarith⟩))
  have h := mul_le_mul_of_nonneg_left (axisShearSquares (U r) (w r) hc) hr.1.le
  have he : (U r * conj (w r)).re = r * (u r * conj (w r)).re := by
    rw [show U r = (r : ℂ) * u r from rfl, mul_assoc, Complex.re_ofReal_mul]
  rw [he] at h
  rw [dF.deriv, Complex.sq_norm, add_comm (|a| * r * _), ← sub_le_iff_le_add,
    le_div_iff₀ (abs_pos.mpr ha)]
  linarith only [h]

#print axioms axisShear

end Pipeflow
