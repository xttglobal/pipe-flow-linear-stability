/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! The speed estimate for large κ. -/

namespace Pipeflow

private theorem speedScale {l κ : ℝ} (hl : 0 ≤ l) (hk : 10000 ≤ κ) (hl3 : l ^ 3 ≤ κ) :
    20 * l ^ 2 ≤ κ := by
  rcases le_total l 20 with h | h
  · linarith only [hk, mul_self_le_mul_self hl h]
  · linarith only [hl3, mul_le_mul_of_nonneg_right h (sq_nonneg l)]

/-- Young's inequality absorbs the square root in the imaginary part estimate. -/
private theorem speedForce {n l κ u A : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ l)
    (hl2 : l ^ 2 ≤ κ) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hi : κ * 2 * u ≤ A + (l / n) * Real.sqrt (A * u)) :
    κ * u ≤ A := by
  have hs := sq_nonneg (Real.sqrt A - l * Real.sqrt u)
  rw [sub_sq, Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hu] at hs
  have hy : 2 * l * Real.sqrt (A * u) ≤ A + l ^ 2 * u := by
    rw [Real.sqrt_mul hA]
    linarith only [hs]
  have hd := mul_le_mul_of_nonneg_right (div_le_self hl hn) (Real.sqrt_nonneg (A * u))
  linarith only [hi, hd, hy, mul_le_mul_of_nonneg_right hl2 hu]

private theorem speedProduct {n κ w u : ℝ} (hn : 1 ≤ n) (hk : 10000 ≤ κ)
    (hw : 0 ≤ w) (hw2 : n * w ^ 2 ≤ κ + u * w) (hub : u ≤ 4 + w / 5) :
    u * w < κ := by
  have hsq := (le_mul_of_one_le_left (sq_nonneg w) hn).trans hw2
  have hprod : u * w ≤ 2 * w ^ 2 / 5 + 20 := by
    linarith only [mul_le_mul_of_nonneg_right hub hw, sq_nonneg (w - 10)]
  linarith only [hk, hsq, hprod]

/-- For κ ≥ 10000, the estimates available above speed three exclude such speeds. -/
theorem speedBound {n l κ w u A c : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ l)
    (hk : 10000 ≤ κ) (hl3 : l^3 ≤ κ) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hA : A = 4*κ + 4*l^2*w/n) (hw2 : n*w^2 ≤ κ+u*w)
    (hc : |c| ≤ 2 + u*w/(n*κ))
    (hi : 3 < |c| → κ*2*u ≤ A + (l/n)*Real.sqrt (A*u)) : |c| ≤ 3 := by
  apply le_of_not_gt
  intro h
  have hk0 : 0 < κ := by linarith only [hk]
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hl2 := speedScale hl hk hl3
  have hterm : 0 ≤ 4 * l ^ 2 * w := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) hw
  have ha : 0 ≤ A := by
    rw [hA]
    exact add_nonneg (mul_nonneg (by norm_num) hk0.le) (div_nonneg hterm hn0.le)
  have hforce := speedForce hn hl (by linarith only [hl2, sq_nonneg l]) hu ha (hi h)
  have hub : u ≤ 4 + w / 5 := by
    apply (mul_le_mul_iff_right₀ hk0).mp
    linarith only [hforce, hA, div_le_self hterm hn, mul_le_mul_of_nonneg_right hl2 hw]
  have hprod := speedProduct hn hk hw hw2 hub
  have hratio := (div_lt_one (mul_pos hn0 hk0)).mpr
    (hprod.trans_le (le_mul_of_one_le_left hk0.le hn))
  linarith only [h, hc, hratio]

end Pipeflow
