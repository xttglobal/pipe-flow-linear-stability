/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two scalar steps in the weighted Cauchy inequality

Optimising the weighted quadratic bound gives the inequality for radial moments. -/
namespace Pipeflow

/-- Pointwise weighted AM–GM: if `p, q ≥ 0` and `w² ≤ p q`, then
`2 t a b w ≤ t² a² p + b² q` for all real `t`. -/
lemma amgm_w {a b t w p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : w ^ 2 ≤ p * q) :
    2 * t * (a * b * w) ≤ t ^ 2 * (a ^ 2 * p) + b ^ 2 * q := by
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0
    have h2 : w ^ 2 ≤ 0 := by linarith
    have hw0 : w = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg w))
    subst hw0
    have := mul_nonneg (sq_nonneg b) hq
    nlinarith
  · have key : p * (t ^ 2 * (a ^ 2 * p) + b ^ 2 * q - 2 * t * (a * b * w)) =
        (t * a * p - b * w) ^ 2 + b ^ 2 * (p * q - w ^ 2) := by ring
    have h1 : 0 ≤ (t * a * p - b * w) ^ 2 + b ^ 2 * (p * q - w ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
    rw [← key] at h1
    have h2 := (mul_nonneg_iff_of_pos_left hp0).mp h1
    linarith

/-- The discriminant step: if `2 t P ≤ t² A + B` for every `t > 0`, with `A, B ≥ 0`, then
`P ≤ √A √B`. -/
lemma disc {P A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → 2 * t * P ≤ t ^ 2 * A + B) : P ≤ Real.sqrt A * Real.sqrt B := by
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (by positivity)
  rcases hA.eq_or_lt with hA0 | hA0
  · exfalso
    have ht : 0 < (B + 1) / (2 * P) := by positivity
    have h1 := h _ ht
    have hPne : P ≠ 0 := hP.ne'
    have e : 2 * ((B + 1) / (2 * P)) * P = B + 1 := by field_simp <;> ring
    rw [e, ← hA0, mul_zero, zero_add] at h1
    linarith
  · have h1 := h (P / A) (div_pos hP hA0)
    have e1 : 2 * (P / A) * P = 2 * (P ^ 2 / A) := by ring
    have hAne : A ≠ 0 := hA0.ne'
    have e2 : (P / A) ^ 2 * A = P ^ 2 / A := by field_simp <;> ring
    rw [e1, e2] at h1
    have h3 : P ^ 2 / A ≤ B := by linarith
    rw [div_le_iff₀ hA0] at h3
    rw [← Real.sqrt_mul hA, show P = Real.sqrt (P ^ 2) from (Real.sqrt_sq hP.le).symm]
    exact Real.sqrt_le_sqrt (le_of_le_of_eq h3 (mul_comm B A))

end Pipeflow
