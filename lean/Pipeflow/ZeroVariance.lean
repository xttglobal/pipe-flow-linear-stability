/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

namespace Pipeflow

open MeasureTheory (volume)
open intervalIntegral

/-- A lower bound on every absolute secant slope forces a lower bound on
the integral of the squared current. Pair each point with its reflection
in the midpoint of the interval. -/
theorem currentVariance {a b q : ℝ} {G : ℝ → ℝ} (hab : a ≤ b) (hq : 0 ≤ q)
    (hc : ContinuousOn G (Set.Icc a b))
    (hs : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t → q * (t-s) ≤ |G t - G s|) :
    (b-a)^3 * q^2 / 12 ≤ ∫ t in a..b, (G t)^2 := by
  have hG : IntervalIntegrable (fun t => G t ^ 2) volume a b :=
    (hc.pow 2).intervalIntegrable_of_Icc hab
  have hR : IntervalIntegrable (fun t => G (a + b - t) ^ 2) volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using (hG.comp_sub_left (a + b)).symm
  have hP : Continuous (fun t : ℝ => 2 * q ^ 2 * (t - (a + b) / 2) ^ 2) :=
    continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
  have hmono := integral_mono_on hab (hP.intervalIntegrable a b) (hG.add hR) fun t ht => by
    have hr : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsep : |q * (t - (a + b - t))| ≤ |G t - G (a + b - t)| := by
      rw [abs_mul, abs_of_nonneg hq]
      rcases le_total (a + b - t) t with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact hs _ hr t ht h
      · rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (G t)]
        exact hs t ht _ hr h
    linarith only [sq_le_sq.mpr hsep, sq_nonneg (G t + G (a + b - t))]
  rw [integral_const_mul, integral_comp_sub_right (fun x : ℝ => x ^ 2), integral_pow,
    integral_add hG hR, integral_comp_sub_left (fun x => G x ^ 2),
    add_sub_cancel_right, add_sub_cancel_left] at hmono
  norm_num at hmono
  linarith only [hmono]

#print axioms currentVariance

end Pipeflow
