/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Pipeflow.SpectralReduction

noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

/-- Upper bound on the logarithmic derivative of a positive radial supersolution. -/
def DiscBarrier (B : ℝ → ℝ) : Prop :=
  ContinuousOn B (Icc 0 1) ∧ B 0 = 0 ∧
    ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ B r ∧
      deriv B r + B r ^ 2 / r ≤ -(578/100) * r

def energyFlux (B : ℝ → ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r:ℂ) * deriv f r - B r * f r) * conj (f r)

def modeMass (u v w : ℂ) : ℝ := Complex.normSq u + Complex.normSq v + Complex.normSq w

def modeFlux (R : ℝ) (B : ℝ → ℝ) (u v w p : ℝ → ℂ) (r : ℝ) : ℂ :=
  energyFlux B u r + energyFlux B v r + energyFlux B w r -
    R * r * p r * conj (u r)

end Pipeflow
