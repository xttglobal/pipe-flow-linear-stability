/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Pipeflow.RadialFlux

namespace Pipeflow
open Set
open scoped ContDiff

/-- Axisymmetric equations written in x = r² for u = r f, w = h and pressure P.
The swirl decouples. -/
def AxisSystem (R l c : ℝ) (f h P : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ P ∧
  f 1 = 0 ∧ h 1 = 0 ∧
  ∀ x ∈ Ioo (0 : ℝ) 1,
    2 * (f x + x * deriv f x) + Complex.I * l * h x = 0 ∧
    Complex.I * (l * R : ℝ) * (1 - x - c : ℝ) * f x + 2 * R * deriv P x =
      radialOp (l^2) f x ∧
    Complex.I * (l * R : ℝ) * (1 - x - c : ℝ) * h x - 2 * R * x * f x +
      Complex.I * (l * R : ℝ) * P x =
      4 * x * deriv (deriv h) x + 4 * deriv h x - (l^2 : ℝ) * h x

end Pipeflow
