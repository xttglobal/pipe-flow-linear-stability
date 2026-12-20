/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Pipeflow

/-- The forcing estimate rules out small κ and bounds the speed for the angular cutoff. -/
theorem tinyProduct {n l κ w u : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ l) (hk : 0 < κ)
    (hl3 : l^3 ≤ κ) (hw : n ≤ w) (hu : 0 ≤ u) (hw2 : n*w^2 ≤ κ+u*w)
    (hforce : (n^2+l^2)*u ≤ 4*κ + 4*l^2*w/n) :
    11/1000 < κ ∧ u ≤ 4*κ/n^2 + 4*w/n := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hw1 := hn.trans hw
  have hw0 := hn0.trans_le hw
  have hn2 := sq_pos_of_pos hn0
  constructor
  · apply lt_of_not_ge
    intro hsmall
    have hl4 : l < 1 / 4 := by
      apply lt_of_not_ge
      intro h
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) h 3, hl3, hsmall]
    have hterm : 0 ≤ 4 * l ^ 2 * w :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) hw0.le
    have hspeed : u ≤ w / 2 := by
      have hcoeff : 1 ≤ n ^ 2 + l ^ 2 :=
        (one_le_pow₀ hn).trans (le_add_of_nonneg_right (sq_nonneg l))
      linarith only [le_mul_of_one_le_left hu hcoeff, hforce, div_le_self hterm hn,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hl4.le 2) hw0.le, hsmall, hw1]
    linarith only [hw2, hsmall, mul_le_mul_of_nonneg_right hspeed hw0.le,
      le_mul_of_one_le_left (sq_nonneg w) hn, (one_le_pow₀ hw1 : 1 ≤ w ^ 2)]
  · apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hn2 (sq_nonneg l))
    refine hforce.trans ?_
    rw [mul_add]
    apply add_le_add
    · rw [add_mul, mul_div_cancel₀ _ hn2.ne']
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg l)
        (div_nonneg (mul_nonneg (by norm_num) hk.le) hn2.le))
    · rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn0.le
      linarith only [mul_nonneg (sq_nonneg n) hw0.le]

end Pipeflow
