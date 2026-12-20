/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ThirdPairing

/-! # Lower bounds for the normalized weighted norm of Ω -/
namespace Pipeflow
open Set

variable {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}

lemma weightMul (hn : 1 ≤ n) (l : ℝ) (W : ℝ → ℂ) (r : ℝ) :
    (n:ℝ)^2 * weighted n l W r ≤ radMass W r := by
  rw [weighted, ← mul_div_assoc, div_le_iff₀ (radialN_pos hn l r), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (radMass_nn _ _)

private lemma dirUpper (hn : 1 ≤ n) (l : ℝ) (W : ℝ → ℂ) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) : radDir n W r ≤ ((n:ℝ)^2+l^2)*wEnergy n l W r := by
  have hN : radialN n l r ≤ (n:ℝ)^2+l^2 :=
    add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (wEnergy_nn hn l W r))
  rw [radDir, wEnergy, mul_add, mul_div_cancel₀ _ (radialN_pos hn l r).ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))

theorem omegaLower (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W) {t : ℝ}
    (he : Moment (wEnergy n l W) 1) (ht : Moment (weighted n l Ω) t) :
    (n:ℝ) ≤ Real.sqrt t ∧ (n:ℝ)^2*dirichletSq n ≤ ((n:ℝ)^2+l^2)*t := by
  have hw := hm.2.2.1
  obtain ⟨p, hp⟩ := hw.wt hn l
  obtain ⟨m, hm'⟩ := hw.mass
  obtain ⟨j, hj⟩ := hw.dir hn
  have ht0 := ht.nonneg fun r _ => weighted_nn hn _ _ r
  have hp0 := hp.nonneg fun r _ => weighted_nn hn _ _ r
  have htp : 1 ≤ t*p := by
    have h := pow_le_pow_left₀ zero_le_one (thirdPairing hn hm he ht hp) 2
    rwa [one_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt hp0] at h
  have hpm : (n:ℝ)^2*p ≤ m := (hp.mul _).mono hm' fun r _ => weightMul hn l W r
  have hme : m ≤ 1 := by
    refine hm'.mono he fun r hr => ?_
    exact (mul_le_of_le_one_left (sq_nonneg ‖W r‖) (pow_le_one₀ hr.1.le hr.2.le)).trans
      (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (radialN_pos hn l r).le))
  have hnt : (n:ℝ)^2 ≤ m*t := calc
    _ ≤ (n:ℝ)^2*(t*p) := le_mul_of_one_le_right (sq_nonneg _) htp
    _ = (n:ℝ)^2*p*t := by ring
    _ ≤ m*t := mul_le_mul_of_nonneg_right hpm ht0
  refine ⟨Real.le_sqrt_of_sq_le (hnt.trans (mul_le_of_le_one_left ht0 hme)), ?_⟩
  rcases le_total (dirichletSq n) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans
      (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ht0)
  have hd := dirichlet_le hw hm.2.2.2.2.1 hm' hj (hm'.nonneg fun r _ => radMass_nn W r)
  have hu : j ≤ ((n:ℝ)^2+l^2)*1 := hj.mono (he.mul _) fun _ hr => dirUpper hn l W hr
  rw [mul_one] at hu
  exact (mul_le_mul_of_nonneg_right hnt h).trans
    ((show m*t*dirichletSq n = dirichletSq n*m*t by ring).le.trans
      (mul_le_mul_of_nonneg_right (hd.trans hu) ht0))

#print axioms omegaLower
end Pipeflow
