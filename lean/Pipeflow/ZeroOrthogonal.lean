/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set

/-- The flux identity for the forced equation gives orthogonality to the regular
comparison solution. Only continuity of the boundary term is needed at the axis. -/
theorem zeroOrthogonal {L : ℝ} {J q Ω ψ z : ℝ → ℂ} (hJ : ZeroRadial L 0 0 J q)
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hψ : ContinuousOn ψ (Icc 0 1))
    (hz : ContinuousOn z (Icc 0 1)) (hw : ψ 1 = 0) (hw' : z 1 = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ψ (z x / x) x ∧
      HasDerivAt z (((1/(x:ℂ) + L) * ψ x + Ω x) / 4) x) :
    endProduct Ω J = 0 := by
  obtain ⟨hcJ, hcq, hJ0, hq0, hdJ, _⟩ := hJ
  let F (x : ℝ) := 4 * (z x * J x - q x * ψ x)
  have hc : ContinuousOn F (Icc 0 1) :=
    continuousOn_const.mul ((hz.mul hcJ).sub (hcq.mul hψ))
  have hdF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (Ω x * J x) x := by
    obtain ⟨hJ', hq'⟩ := hdJ x hx
    obtain ⟨hψ', hz'⟩ := hd x hx
    refine (((hz'.mul hJ').sub (hq'.mul hψ')).const_mul 4).congr_deriv ?_
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun x => Ω x * J x) zero_le_one hc hdF
    ((hΩ.mul hcJ).intervalIntegrable_of_Icc zero_le_one)
  simpa [endProduct, F, hw, hw', hJ0, hq0] using h

#print axioms zeroOrthogonal

end Pipeflow
