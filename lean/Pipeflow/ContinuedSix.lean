/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveBoundary
import Mathlib.Analysis.Complex.SqrtDeriv

/-! # Six-component solutions in the open right half-plane -/
noncomputable section
namespace Pipeflow
open Set Filter
open scoped Topology

/-- The entries are Y, Ω, W and their three Euler derivatives, in that order. -/
abbrev SixState := Fin 6 → ℂ

/-- The first-order equation at x, with v the derivative with respect to x. -/
def SixAt (n : ℕ) (l κ c : ℝ) (x : ℂ) (u v : SixState) : Prop :=
  2*x*v 0 = u 3 ∧ 2*x*v 1 = u 4 ∧ 2*x*v 2 = u 5 ∧
  SixRows n l κ c x (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (2*x*v 3) (2*x*v 4) (2*x*v 5)

/-- A continuation of the given radial state, including its value at the axis.
The real trace includes the wall. The last conjunct specifies the regular germ. -/
def ContinuedSix (n : ℕ) (l κ c : ℝ) (Y Ω W : ℝ → ℂ) (q : ℂ → SixState) : Prop :=
  q 0 = 0 ∧ ContinuousWithinAt q {x | 0 < x.re} 0 ∧
  (∀ x : ℂ, 0 < x.re → q x ≠ 0 ∧ ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) ∧
  (∀ r ∈ Ioc (0:ℝ) 1, q ((r:ℂ)^2) = ![Y r, Ω r, W r, euler Y r, euler Ω r, euler W r]) ∧
  ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
    ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x

end Pipeflow
