/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RadialFlux
import Pipeflow.ZeroContinuation

namespace Pipeflow
open Set
open scoped ContDiff

/-- A nonzero regular profile gives a radial solution that is nontrivial
arbitrarily close to the axis. -/
theorem zeroFlux {L κ c : ℝ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, radialOp L g x = Complex.I * κ * (1-x-c : ℝ) * g x)
    (hne : ∃ x ∈ Ioo (0 : ℝ) 1, radialLift g x ≠ 0) :
    ZeroRadial L κ c (radialLift g) (radialFlux g) := by
  obtain ⟨hc, hp, h₀, hp₀, laws⟩ := radialFluxLaws hg L
  have hs : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (radialLift g) (radialFlux g x / x) x ∧
      HasDerivAt (radialFlux g)
        (((1 / (x : ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) * radialLift g x) / 4) x := by
    intro x hx
    obtain ⟨hΩ, hflux⟩ := laws x hx
    refine ⟨hΩ, hflux.congr_deriv ?_⟩
    simp only [radialLift, hd x hx]
    ring
  exact ⟨hc.continuousOn, hp.continuousOn, h₀, hp₀, hs,
    zeroContinuation hc.continuousOn hp.continuousOn hs hne⟩

end Pipeflow
