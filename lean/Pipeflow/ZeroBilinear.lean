/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Pipeflow.ZeroTest

namespace Pipeflow
open Set

/-- Apply the three sign tests to the last integral after expanding both solutions
in their respective pairs of columns. -/
theorem endDominates {A B C D f g : ℝ → ℂ} {p : ℂ} {d M : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hC : ContinuousOn C (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 * (A t + p * B t))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 * (C t + (d : ℂ) * D t))
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hp : 0 ≤ p.re) (hd : 0 ≤ d) (hM : 0 ≤ M) (ht : ProductSigns M A B C D) :
    M * ‖f 0‖ * ‖g 0‖ < ‖endProduct f g‖ := by
  have integrable {U V : ℝ → ℂ} (hU : ContinuousOn U (Icc 0 1))
      (hV : ContinuousOn V (Icc 0 1)) :
      IntervalIntegrable (fun t => U t * V t) MeasureTheory.volume 0 1 :=
    (hU.mul hV).intervalIntegrable_of_Icc zero_le_one
  have iAC := integrable hA hC
  have iAD := integrable hA hD
  have iBC := integrable hB hC
  have iBD := integrable hB hD
  have expand : endProduct f g =
      (endProduct A C + endProduct A D * d + p * (endProduct B C + endProduct B D * d)) *
        (f 0 * g 0) := by
    unfold endProduct
    calc
      _ = ∫ t in (0 : ℝ)..1, (A t * C t + A t * D t * d +
          p * (B t * C t + B t * D t * d)) * (f 0 * g 0) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro t ht'
        dsimp only
        rw [hf t ht', hg t ht']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_add (iAC.add (iAD.mul_const (d : ℂ)))
            ((iBC.add (iBD.mul_const (d : ℂ))).const_mul p),
          intervalIntegral.integral_add iAC (iAD.mul_const (d : ℂ)),
          intervalIntegral.integral_const_mul p,
          intervalIntegral.integral_add iBC (iBD.mul_const (d : ℂ)),
          intervalIntegral.integral_mul_const (d : ℂ),
          intervalIntegral.integral_mul_const (d : ℂ)]
  rw [expand, Complex.norm_mul, Complex.norm_mul (f 0), mul_assoc M]
  exact mul_lt_mul_of_pos_right (zeroLastTest hM hd hp ht.1 ht.2.1 ht.2.2)
    (mul_pos (norm_pos_iff.mpr hf0) (norm_pos_iff.mpr hg0))

end Pipeflow
