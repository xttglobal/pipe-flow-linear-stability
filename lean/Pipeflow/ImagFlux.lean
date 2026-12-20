/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FluxMaximum

namespace Pipeflow
open Set
open scoped ComplexConjugate

/-- The imaginary flux bounds the frequency by the advection and shear terms. -/
theorem imagFlux {R a : ℝ} {s : ℂ} {u v w F : ℝ → ℂ} (hR : 0 < R)
    (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt F d r ∧
      d.im = R*r*((s.im + a*profile r)*modeMass (u r) (v r) (w r) -
        (2*(r:ℂ)*u r*conj (w r)).im)) : |s.im| ≤ |a| + 1 := by
  have bound (σ : ℝ) (hσ : |σ| = 1) : σ * s.im - (|a| + 1) ≤ 0 := by
    refine fluxUpper (F := fun r => σ * (F r).im)
      (m := fun r => R * r * modeMass (u r) (v r) (w r))
      ((Complex.continuous_im.comp_continuousOn' hc).const_mul σ) (by rw [he]) ?_ ?_ ?_
    · intro r hr
      exact mul_nonneg (mul_pos hR hr.1).le (massNonneg _ _ _)
    · obtain ⟨r, hr, h⟩ := hne
      exact ⟨r, hr, mul_pos (mul_pos hR hr.1) (massPos h)⟩
    intro r hr
    obtain ⟨d, hf, h⟩ := hd r hr
    refine ⟨σ * d.im, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hf).const_mul σ, ?_⟩
    have ha : |σ * (a * profile r)| ≤ |a| := by
      rw [abs_mul, hσ, one_mul, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      unfold profile
      exact abs_le.mpr ⟨by nlinarith [hr.1, hr.2], by linarith [sq_nonneg r]⟩
    have hs : |σ * (2 * (r:ℂ) * u r * conj (w r)).im| ≤ modeMass (u r) (v r) (w r) := by
      rw [abs_mul, hσ, one_mul]
      exact (Complex.abs_im_le_norm _).trans (shearBound _ _ _ hr)
    rw [h, mul_left_comm _ (R * r), mul_left_comm σ (R * r)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hR hr.1).le
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (massNonneg (u r) (v r) (w r)),
      (abs_le.mp hs).2]
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by simp)], by linarith only [bound 1 (by simp)]⟩

#print axioms imagFlux

end Pipeflow
