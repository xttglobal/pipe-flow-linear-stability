/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxisSystem
import Pipeflow.ZeroContinuation
import Pipeflow.ZeroMonotone

namespace Pipeflow
open Set

/-- The wall conditions force zero radial flux. If the radial operator also
vanished throughout the interior, the homogeneous branch would have positive
modulus at the wall, contradicting the boundary value of the lift. -/
theorem axisNonzero {R l c : ℝ} {f h P : ℝ → ℂ} (hs : AxisSystem R l c f h P)
    (hne : ∃ x ∈ Ioo (0:ℝ) 1, f x ≠ 0) :
    radialFlux f 1 = 0 ∧ ∃ x ∈ Ioo (0:ℝ) 1, radialLift (radialOp (l^2) f) x ≠ 0 := by
  obtain ⟨hf, hh, _, hf₁, hh₁, heq⟩ := hs
  constructor
  · have hdiv : EqOn (fun x : ℝ => 2 * (f x + x * deriv f x) + Complex.I * l * h x)
        (fun _ => 0) (Ioo 0 1) := fun x hx => (heq x hx).1
    have hd := (contDiff_infty_iff_deriv.mp hf).2.continuous
    have hwall := hdiv.closure
      ((continuous_const.mul (hf.continuous.add (Complex.continuous_ofReal.mul hd))).add
        (continuous_const.mul hh.continuous)) continuous_const
      (show (1 : ℝ) ∈ closure (Ioo 0 1) by
        rw [closure_Ioo zero_ne_one]
        exact right_mem_Icc.mpr zero_le_one)
    have hd₁ : deriv f 1 = 0 := by simpa [hf₁, hh₁] using hwall
    simp [radialFlux, hf₁, hd₁]
  · by_contra hzero
    obtain ⟨hΩ, hp, hΩ₀, hp₀, hlaws⟩ := radialFluxLaws hf (l^2)
    have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (radialLift f) (radialFlux f x / x) x ∧
        HasDerivAt (radialFlux f)
          (((1/(x : ℂ) + (l^2 : ℝ) + Complex.I * (0 : ℝ) * (1-x-c : ℝ)) *
            radialLift f x) / 4) x := by
      intro x hx
      have hz : radialLift (radialOp (l^2) f) x = 0 := by
        by_contra hn
        exact hzero ⟨x, hx, hn⟩
      simpa [hz] using hlaws x hx
    have hΩne : ∃ x ∈ Ioo (0 : ℝ) 1, radialLift f x ≠ 0 := by
      obtain ⟨x, hx, hfx⟩ := hne
      exact ⟨x, hx, mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx.1).ne') hfx⟩
    have hr : ZeroRadial (l^2) 0 c (radialLift f) (radialFlux f) :=
      ⟨hΩ.continuousOn, hp.continuousOn, hΩ₀, hp₀, hd,
        zeroContinuation hΩ.continuousOn hp.continuousOn hd hΩne⟩
    have hpos := (zeroMonotone (sq_nonneg l) hr).2.2 1 ⟨zero_lt_one, le_rfl⟩
    simp [radialLift, hf₁] at hpos

#print axioms axisNonzero

end Pipeflow
