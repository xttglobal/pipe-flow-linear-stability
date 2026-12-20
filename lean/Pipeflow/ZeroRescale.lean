/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set

private theorem endLambda_sq_mul_Q {κ c y : ℝ} (hk : 0 ≤ κ) (hy : 0 < y) (s : ℝ) :
    endLambda κ c y ^ 2 * endQ (y / (y + |c|)) (endSign c) s =
      y ^ 2 * κ * (1 - endX y s - c) := by
  have hd : 0 < y + |c| := add_pos_of_pos_of_nonneg hy (abs_nonneg c)
  have hsign : endSign c * |c| = c := by
    by_cases hc : 0 ≤ c
    · simp [endSign, hc, abs_of_nonneg hc]
    · simp [endSign, hc, abs_of_neg (lt_of_not_ge hc)]
  have hQ : (y + |c|) * endQ (y / (y + |c|)) (endSign c) s = 1 - endX y s - c := by
    rw [endQ, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_left_comm (y + |c|),
      mul_sub (y + |c|), mul_one, mul_div_cancel₀ _ hd.ne', add_sub_cancel_left, hsign, endX]
    ring
  rw [endLambda, mul_pow, Real.sq_sqrt (mul_nonneg hk hd.le), ← mul_assoc,
    mul_assoc (y ^ 2 * κ), hQ]

/-- Pull the radial equation back to the unit interval, scaling the flux by the interval length. -/
theorem zeroRescale {l κ c y : ℝ} {Ω p : ℝ → ℂ} (hk : 0 ≤ κ) (hy : 0 < y) (hcap : y ≤ 5/8)
    (h : ZeroRadial (l^2) κ c Ω p) :
    EndSystem y (l*y) (y/(y+|c|)) (endSign c) (endLambda κ c y)
      (fun s => Ω (endX y s)) (fun s => (y:ℂ) * p (endX y s)) := by
  obtain ⟨hΩ, hp, _, _, hderiv, _⟩ := h
  have hx (s : ℝ) : HasDerivAt (endX y) y s :=
    (hasDerivAt_const_mul (x := s) y).const_add (1 - y)
  have hcont : ContinuousOn (endX y) (Icc 0 1) :=
    fun s _ => (hx s).continuousAt.continuousWithinAt
  have hmap : MapsTo (endX y) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    unfold endX
    exact ⟨by linarith [mul_nonneg hy.le hs.1], by linarith [mul_le_mul_of_nonneg_left hs.2 hy.le]⟩
  refine ⟨hΩ.comp hcont hmap, continuousOn_const.mul (hp.comp hcont hmap), ?_⟩
  intro s hs
  have hs' : endX y s ∈ Ioo (0 : ℝ) 1 := by
    unfold endX
    exact ⟨by linarith [mul_pos hy hs.1], by linarith [mul_lt_mul_of_pos_left hs.2 hy]⟩
  obtain ⟨hΩ', hp'⟩ := hderiv _ hs'
  constructor
  · refine (hΩ'.scomp s (hx s)).congr_deriv ?_
    rw [Complex.real_smul, mul_div_assoc]
  · refine ((hp'.scomp s (hx s)).const_mul (y : ℂ)).congr_deriv ?_
    rw [Complex.real_smul, endLambda_sq_mul_Q hk hy]
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

#print axioms zeroRescale

end Pipeflow
