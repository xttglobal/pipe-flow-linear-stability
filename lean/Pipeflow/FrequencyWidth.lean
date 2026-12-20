/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Angular and combined frequency bounds. -/

namespace Pipeflow

/-- Above the proposed angular cutoff the two terms in the speed bound
are each at most `w`. -/
private theorem speedAboveCut {n κ w u : ℝ}
    (hn : 34 ≤ n) (hw : n ≤ w) (hcut : 4 * κ ≤ n ^ 3)
    (hu : u ≤ 4 * κ / n ^ 2 + 4 * w / n) : u ≤ 2 * w := by
  have hn0 : 0 < n := by linarith only [hn]
  have h₁ : 4 * κ / n ^ 2 ≤ n := by
    apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
    linarith only [hcut]
  have h₂ : 4 * w / n ≤ w := by
    apply (div_le_iff₀ hn0).mpr
    exact mul_le_mul_of_nonneg_right (show 4 ≤ n by linarith only [hn])
      (hn0.le.trans hw) |>.trans_eq (mul_comm n w)
  linarith only [hu, h₁, h₂, hw]

theorem angularCut {n κ w u : ℝ}
    (hn : 34 ≤ n) (hw : n ≤ w) (hκ : 0 ≤ κ)
    (hw2 : n * w ^ 2 ≤ κ + u * w)
    (hu : u ≤ 4*κ/n^2 + 4*w/n) : n^3 < 4*κ := by
  by_contra! hcut
  have hn0 : 0 < n := by linarith only [hn]
  have hw0 := hn0.trans_le hw
  have hforce := mul_le_mul_of_nonneg_right (speedAboveCut hn hw hcut hu) hw0.le
  have henergy : n * w ^ 2 ≤ 2 * (κ + w ^ 2) := by
    linarith only [hw2, hκ, hforce]
  have hcube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hw 2) hn0.le
  linarith only [henergy, hcut, hcube, sq_pos_of_pos hw0,
    mul_le_mul_of_nonneg_right hn (sq_nonneg w)]

/-- Split at `n = 8 l / 5` to control the square root by a rational
multiple of one frequency. -/
theorem frequencyWidth {n l κ : ℝ}
    (hn : 1 ≤ n) (hl : 0 ≤ l) (hk : 10000 ≤ κ)
    (hn3 : n^3 < 4*κ) (hl3 : l^3 ≤ κ) :
    (Real.sqrt (n^2+l^2))^3 < (189/100 : ℝ)^3 * κ := by
  have hn0 : 0 < n := by linarith only [hn]
  have hs := add_nonneg (sq_nonneg n) (sq_nonneg l)
  by_cases h : n ^ 2 ≤ (64 / 25) * l ^ 2
  · have hb : Real.sqrt (n ^ 2 + l ^ 2) < 189 / 100 * l := by
      apply (Real.sqrt_lt hs (mul_nonneg (by norm_num) hl)).mpr
      linarith only [h, sq_pos_of_pos hn0]
    have hc := pow_lt_pow_left₀ hb (Real.sqrt_nonneg _) (by decide : 3 ≠ 0)
    rw [mul_pow] at hc
    exact hc.trans_le (mul_le_mul_of_nonneg_left hl3 (by norm_num))
  · have hb : Real.sqrt (n ^ 2 + l ^ 2) ≤ 119 / 100 * n := by
      apply (Real.sqrt_le_left (mul_nonneg (by norm_num) hn0.le)).mpr
      linarith only [not_le.mp h, sq_nonneg n]
    have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 3
    rw [mul_pow] at hc
    linarith only [hc, hn3, hk]

end Pipeflow
