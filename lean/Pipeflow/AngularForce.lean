/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux

namespace Pipeflow
open Set
open scoped ComplexConjugate

/-- The angular energy is diagonal in the components of orders n+1, n-1 and n. -/
theorem angularForce (a : ℝ) (n : ℤ) (u v w : ℂ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ E : ℝ, r * (dissipation a n - a^2 - 578/100) * modeMass u v w ≤ E ∧
    ((((n:ℂ)^2+1)*u + 2*Complex.I*n*v) * conj u +
     (((n:ℂ)^2+1)*v - 2*Complex.I*n*u) * conj v + (n:ℂ)^2*w*conj w) / r = E := by
  let P := Complex.normSq (u + Complex.I * v) / 2
  let M := Complex.normSq (u - Complex.I * v) / 2
  refine ⟨(((n:ℝ) + 1)^2 * P + ((n:ℝ) - 1)^2 * M + (n:ℝ)^2 * Complex.normSq w) / r,
    ?_, ?_⟩
  · have hmass : modeMass u v w = P + M + Complex.normSq w := by
      unfold modeMass P M
      rw [Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_I]
      ring
    have horder (k : ℝ) (hk : (|(n:ℝ)| - 1)^2 ≤ k^2 + 578/100) :
        r^2 * (dissipation a n - a^2 - 578/100) ≤ k^2 := by
      rw [dissipation, add_sub_cancel_left, Nat.cast_natAbs, Int.cast_abs]
      have hr2 : r^2 ≤ 1 := by nlinarith only [hr.1, hr.2]
      refine (mul_le_of_le_one_left (sub_nonneg.mpr (le_max_left _ _)) hr2).trans ?_
      exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (sq_nonneg _)) hk)
    have hp := horder (n + 1) (by linarith only [sq_abs (n:ℝ), neg_le_abs (n:ℝ)])
    have hm := horder (n - 1) (by linarith only [sq_abs (n:ℝ), le_abs_self (n:ℝ)])
    have hw := horder n (by linarith only [sq_abs (n:ℝ), abs_nonneg (n:ℝ)])
    have hP : 0 ≤ P := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    have hM : 0 ≤ M := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    rw [hmass, le_div_iff₀ hr.1]
    linarith only [mul_le_mul_of_nonneg_right hp hP, mul_le_mul_of_nonneg_right hm hM,
      mul_le_mul_of_nonneg_right hw (Complex.normSq_nonneg w)]
  · rw [Complex.ofReal_div]
    congr 1
    unfold P M
    push_cast
    simp only [← Complex.mul_conj, map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring

end Pipeflow
