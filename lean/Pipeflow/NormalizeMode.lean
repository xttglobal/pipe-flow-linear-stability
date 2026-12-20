/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PairDensities

/-! # Normalization by the radial energy -/
noncomputable section
namespace Pipeflow
open Set

lemma euler_scale (a : ℂ) (f : ℝ → ℂ) :
    euler (fun r => a*f r) = fun r => a*euler f r := by
  funext r
  rw [euler, deriv_const_mul_field, euler, mul_left_comm]

private lemma scaleRows {n : ℕ} {l κ c : ℝ} {x Y Ω W y o w h k m : ℂ}
    (hs : SixRows n l κ c x Y Ω W y o w h k m) (a : ℂ) :
    SixRows n l κ c x (a*Y) (a*Ω) (a*W) (a*y) (a*o) (a*w) (a*h) (a*k) (a*m) := by
  dsimp only [SixRows] at hs ⊢
  rw [hs.1, hs.2.1, hs.2.2]
  exact ⟨by ring, by ring, by ring⟩

theorem scaleMode {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}
    (hm : SixMode n l κ c Y Ω W) {a : ℂ} (ha : a ≠ 0) :
    SixMode n l κ c (fun r => a*Y r) (fun r => a*Ω r) (fun r => a*W r) := by
  obtain ⟨hy, ho, hw, hy1, hw1, hd1, hs, r, hr, hne⟩ := hm
  refine ⟨hy.mul_left contDiff_const, ho.mul_left contDiff_const, hw.mul_left contDiff_const,
    by simp only [hy1, mul_zero], by simp only [hw1, mul_zero], by simp only [euler_scale, hd1, mul_zero],
    fun t ht => ?_, r, hr, hne.imp (mul_ne_zero ha) (mul_ne_zero ha)⟩
  simp only [euler_scale]
  exact scaleRows (hs t ht) a

theorem normalizeMode {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ} (hn : 1 ≤ n)
    (hm : SixMode n l κ c Y Ω W) (hW : ∃ r ∈ Ioo (0:ℝ) 1, W r ≠ 0) :
    ∃ Y Ω W, SixMode n l κ c Y Ω W ∧ Moment (wEnergy n l W) 1 := by
  obtain ⟨e, he⟩ := hm.2.2.1.we hn l
  obtain ⟨r, hr, hwr⟩ := hW
  have hpos : 0 < e := he.pos (fun t _ => wEnergy_nn hn l W t)
    ⟨r, hr, add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (radialN_pos hn l r).le)
      (pow_pos (norm_pos_iff.mpr hwr) 2)⟩
  let a : ℂ := (Real.sqrt e : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
  refine ⟨_, _, _, scaleMode hm ha, ?_⟩
  have he1 : ‖a‖^2 * e = 1 := by
    unfold a
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
      sq_abs, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  rw [← he1]
  refine (he.mul (‖a‖^2)).congr fun t _ => ?_
  simp only [wEnergy, euler_scale, norm_mul, mul_pow]
  ring

#print axioms normalizeMode
end Pipeflow
