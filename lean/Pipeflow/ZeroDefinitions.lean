/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement

/-! # The two scalar equations and their four terminal integrals

Here x is the squared radius, p is x times the derivative of Ω, and
the last interval is affinely parametrised by s in [0,1]. Keeping the
flux variable avoids differentiating a square root at the axis.
-/
noncomputable section
namespace Pipeflow
open Set ComplexConjugate

/-- A nontrivial regular branch at the axis. The last condition just
precludes the solution vanishing in any neighbourhood of zero. -/
def ZeroRadial (L κ c : ℝ) (Ω p : ℝ → ℂ) : Prop :=
  ContinuousOn Ω (Icc 0 1) ∧ ContinuousOn p (Icc 0 1) ∧ Ω 0 = 0 ∧ p 0 = 0 ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ω (p x / x) x ∧
    HasDerivAt p (((1/(x : ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) * Ω x) / 4) x) ∧
  ∀ d : ℝ, 0 < d → ∃ x ∈ Ioo 0 d, Ω x ≠ 0

def endX (y s : ℝ) := 1 - y + y * s
def endQ (w σ s : ℝ) := w * (1-s) - σ * (1-w)
def endLambda (κ c y : ℝ) := y * Real.sqrt (κ * (y + |c|))
def endSign (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1
def endAllowance (y : ℝ) : ℝ := if y = 5/8 then 3/5 else 6

/-- A column on the last interval. The state is (f,x df/ds).
λ = 0 gives the real comparison equation. -/
def EndSystem (y b w σ lam : ℝ) (f p : ℝ → ℂ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ContinuousOn p (Icc 0 1) ∧
  ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt f (p s / endX y s) s ∧
    HasDerivAt p (((((y^2 / endX y s + b^2 : ℝ) : ℂ) +
      Complex.I * (lam^2 * endQ w σ s : ℝ)) * f s) / 4) s

def EndColumn (y b w σ lam : ℝ) (v q : ℂ) (f : ℝ → ℂ) : Prop :=
  ∃ p, EndSystem y b w σ lam f p ∧ f 0 = v ∧ p 0 = q

def endProduct (f g : ℝ → ℂ) := ∫ s in (0 : ℝ)..1, f s * g s

/-- The three real product inequalities of Computation 3.1. -/
def ProductSigns (M : ℝ) (A B C D : ℝ → ℂ) : Prop :=
  let a := endProduct A C
  let f := endProduct A D
  let g := endProduct B C
  let h := endProduct B D
  M * ‖g‖ < (a * conj g).re ∧
  M * ‖h‖ < (a * conj h + f * conj g).re ∧
  0 < (f * conj h).re

end Pipeflow
