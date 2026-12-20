/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Tactic.Linarith

/-! # Bounds for the two scales at the terminal interval -/

namespace Pipeflow

theorem zeroScales {κ c y : ℝ} (hk : 0 < κ) (hy : 0 < y) (h : endLambda κ c y = 56) :
    (|c| ≤ 4*y → 2*y + 4*(13/Real.sqrt (κ*y)) ≤ 6*y) ∧
    (4*y ≤ |c| → 2*(13/Real.sqrt (κ*(|c|/2))) ≤ y ∧
      2*y + 4*(13/Real.sqrt (κ*y)) ≤ 5*(|c|/2-y)) := by
  -- Compare the squared lengths after clearing the square root at scale x.
  have bound {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
      (hs : y^2 * (y + |c|) ≤ t^2 * x) : 4 * (13 / Real.sqrt (κ*x)) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hk hx))]
    refine le_trans (b := endLambda κ c y) (by linarith only [h]) ?_
    unfold endLambda
    apply (sq_le_sq₀ (mul_nonneg hy.le (Real.sqrt_nonneg _))
      (mul_nonneg ht (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hk.le (add_nonneg hy.le (abs_nonneg c))),
      Real.sq_sqrt (mul_pos hk hx).le]
    linarith only [mul_le_mul_of_nonneg_left hs hk.le]
  constructor
  · intro hc
    have hs : y^2 * (y + |c|) ≤ (4*y)^2 * y := by
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg y), pow_pos hy 3]
    linarith only [bound hy (by linarith only [hy]) hs]
  · intro hc
    constructor
    · have hs : y^2 * (y + |c|) ≤ (2*y)^2 * (|c|/2) := by
        linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg y), pow_pos hy 3]
      have hx : 0 < |c|/2 := by linarith
      linarith only [bound hx (by linarith only [hy]) hs]
    · have hz : 0 ≤ |c| - 4*y := sub_nonneg.mpr hc
      have hp : y * (y + |c|) ≤ (5*(|c|/2-y) - 2*y)^2 := by
        linarith only [sq_nonneg y, mul_nonneg hy.le hz, sq_nonneg (|c| - 4*y)]
      have hs : y^2 * (y + |c|) ≤ (5*(|c|/2-y) - 2*y)^2 * y := by
        linarith only [mul_le_mul_of_nonneg_left hp hy.le]
      linarith only [bound hy (by linarith only [hy, hc]) hs]

end Pipeflow
