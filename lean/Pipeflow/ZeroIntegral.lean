/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions

/-! # Nonvanishing from dominance of the last interval -/

namespace Pipeflow
open Set intervalIntegral

/-- A strict lower bound on the rescaled terminal integral rules out
cancellation with the integral on the initial interval. -/
theorem integralNonzero {Ω J : ℝ → ℂ} {M y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hJ : ContinuousOn J (Icc 0 1))
    (hm : MonotoneOn (fun t => ‖J t‖) (Icc 0 1))
    (hi : (∫ t in (0:ℝ)..(1-y), ‖Ω t‖) ≤ M*y*‖Ω (1-y)‖)
    (ht : M * ‖Ω (1-y)‖ * ‖J (1-y)‖ <
      ‖endProduct (fun s => Ω (endX y s)) (fun s => J (endX y s))‖) :
    endProduct Ω J ≠ 0 := by
  have he : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy1, sub_le_self _ hy.le⟩
  have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) he.2
  have hL := ((hΩ.mul hJ).mono hsub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) he.1
  have hR := ((hΩ.mul hJ).mono (Icc_subset_Icc he.1 le_rfl)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) he.2
  have hscale : y • endProduct (fun s => Ω (endX y s)) (fun s => J (endX y s)) =
      ∫ t in (1-y)..1, Ω t * J t := by
    simpa only [endProduct, endX, mul_zero, add_zero, mul_one, sub_add_cancel] using
      smul_integral_comp_add_mul (a := 0) (b := 1) (fun t => Ω t * J t) y (1-y)
  intro hz
  have hsum := (integral_add_adjacent_intervals hL hR).trans hz
  simp only [Pi.mul_apply] at hsum
  rw [← hscale] at hsum
  have heq := congrArg (fun z : ℂ => ‖z‖) (eq_neg_of_add_eq_zero_left hsum)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hy.le] at heq
  apply (mul_lt_mul_of_pos_left ht hy).not_ge
  rw [← heq]
  calc
    ‖∫ t in (0:ℝ)..(1-y), Ω t * J t‖ ≤ ∫ t in (0:ℝ)..(1-y), ‖Ω t * J t‖ :=
      norm_integral_le_integral_norm he.1
    _ ≤ ∫ t in (0:ℝ)..(1-y), ‖Ω t‖ * ‖J (1-y)‖ := by
      refine integral_mono_on he.1 hL.norm
        (((hΩ.mono hsub).intervalIntegrable_of_Icc he.1).norm.mul_const _) ?_
      intro t h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm (hsub h) he h.2) (norm_nonneg _)
    _ ≤ M*y*‖Ω (1-y)‖ * ‖J (1-y)‖ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    _ = y * (M * ‖Ω (1-y)‖ * ‖J (1-y)‖) := by rw [mul_comm M y, mul_assoc y, mul_assoc y]

end Pipeflow
