/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourSepJoin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # One-sided rates in the derivative test

The direction right selects the forward polynomial piece at a saturation point.
There is no rescaling of time in these formulae. -/
noncomputable section
namespace Pipeflow.Contour
open Set

def side (right : Bool) (t : ℝ) : Set ℝ := if right then Ici t else Iic t

def speed₁ (n : ℕ) (l : ℝ) : ℂ := 1 + Complex.I * eta n l
def speed₂ : ℂ := 1 - 9/25*Complex.I

def weightRate (n : ℕ) (l t : ℝ) (right : Bool) : ℝ :=
  if mSq n l t < 49 ∨ (mSq n l t = 49 ∧ right = false) then l^2/49 else 0

end Pipeflow.Contour
