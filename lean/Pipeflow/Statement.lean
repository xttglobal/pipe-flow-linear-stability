/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stability of Hagen–Poiseuille flow

The convention is exp(s t + i n θ + i α z). The unknowns are complex, so the
estimate also applies to real data. The pressure gradient driving the basic
flow is fixed. All suprema below are real. Attainment on each fibre and the
least-upper-bound property across fibres are part of the assertion.
-/
noncomputable section
namespace Pipeflow

open MeasureTheory ComplexConjugate
open scoped ContDiff RealInnerProductSpace NNReal

def profile (r : ℝ) : ℝ := 1 - r ^ 2

/-- Regularity at the axis of a scalar Fourier coefficient of order j.
Only the restriction to the closed radius is used. -/
def AxisRegular (j : ℤ) (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧
    ∀ r ∈ Set.Icc (0 : ℝ) 1, f r = (r : ℂ) ^ j.natAbs * g (r ^ 2)

/-- Scalar Laplacian in the (α,n) fibre. -/
def radialLap (α : ℝ) (n : ℤ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + deriv f r / r - ((n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (α : ℂ) ^ 2) * f r

/-- Cylindrical velocity components u,v,w and pressure p, in physical time.
For cylindrical amplitudes u,v the Cartesian fields uₓ ± i uᵧ have angular
factors exp(i(n ± 1)θ) multiplying u ± i v. -/
def ModeEquations (R α : ℝ) (n : ℤ) (s : ℂ) (u v w p : ℝ → ℂ) : Prop :=
  AxisRegular (n + 1) (fun r => u r + Complex.I * v r) ∧
  AxisRegular (n - 1) (fun r => u r - Complex.I * v r) ∧
  AxisRegular n w ∧ AxisRegular n p ∧
  u 1 = 0 ∧ v 1 = 0 ∧ w 1 = 0 ∧
  ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    let z := s + Complex.I * α * profile r
    let a := Complex.I * n
    deriv u r + (u r + a * v r) / r + Complex.I * α * w r = 0 ∧
    z * u r + deriv p r =
      (radialLap α n u r - (u r + 2 * a * v r) / (r : ℂ) ^ 2) / R ∧
    z * v r + a * p r / r =
      (radialLap α n v r - (v r - 2 * a * u r) / (r : ℂ) ^ 2) / R ∧
    z * w r - 2 * r * u r + Complex.I * α * p r = radialLap α n w r / R

def RadialEigen (R α : ℝ) (n : ℤ) (s : ℂ) : Prop :=
  ∃ u v w p, ModeEquations R α n s u v w p ∧
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0

abbrev DiscPoint := Fin 2 → ℝ
def unitDisc : Set DiscPoint := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
def discMeasure : Measure DiscPoint := volume.restrict unitDisc
abbrev DiscScalar := Lp ℂ 2 discMeasure
abbrev DiscVector := Fin 3 → DiscScalar

/-- Testing the first derivatives of the zero-extended velocity imposes zero
trace on the velocity. Second velocity derivatives and pressure derivatives
use interior tests. -/
def DiscD (wall : Prop) (i : Fin 2) (f g : DiscScalar) : Prop :=
  ∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (wall ∨ tsupport φ ⊆ unitDisc) →
    (∫ x, φ x * g x ∂discMeasure) =
      -∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂discMeasure

def rotate (a : ℝ) (x : DiscPoint) : DiscPoint :=
  ![Real.cos a * x 0 - Real.sin a * x 1, Real.sin a * x 0 + Real.cos a * x 1]

def Angular (n : ℤ) (f : DiscPoint → ℂ) : Prop :=
  ∀ a : ℝ, ∀ᵐ x ∂discMeasure,
    f (rotate a x) = Complex.exp (Complex.I * n * a) * f x

/-- Angular type in Cartesian components. The rotation of the radial
and azimuthal unit vectors accounts for both shifts by one. -/
def ModeType (n : ℤ) (u : DiscVector) (p : DiscScalar) : Prop :=
  Angular (n+1) (fun x => u 0 x + Complex.I * u 1 x) ∧
  Angular (n-1) (fun x => u 0 x - Complex.I * u 1 x) ∧
  Angular n (u 2) ∧ Angular n p

/-- The no-slip modal equations. The fields are in Cartesian
components on the disc. The derivative witnesses give u ∈ H² ∩ H¹₀
and p ∈ H¹. The pressure is allowed a constant at (α,n) = (0,0). -/
def Eigen (R α : ℝ) (n : ℤ) (s : ℂ) : Prop :=
  ∃ (u : DiscVector) (p : DiscScalar) (d : Fin 2 → DiscVector)
    (dd : Fin 2 → Fin 2 → DiscVector) (dp : Fin 2 → DiscScalar),
    u ≠ 0 ∧ ModeType n u p ∧
    (∀ i j, DiscD True i (u j) (d i j)) ∧
    (∀ i k j, DiscD False k (d i j) (dd i k j)) ∧
    (∀ i, DiscD False i p (dp i)) ∧
    ∀ᵐ x ∂discMeasure,
      let z := s + Complex.I * α * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
      let W := (x 0 : ℂ)*u 0 x + (x 1 : ℂ)*u 1 x
      let G : Fin 3 → ℂ := ![dp 0 x, dp 1 x, Complex.I * α * p x]
      d 0 0 x + d 1 1 x + Complex.I * α * u 2 x = 0 ∧
      ∀ j : Fin 3, z * u j x - (if j = 2 then 2 * W else 0) + G j =
        (dd 0 0 j x + dd 1 1 j x - (α : ℂ)^2 * u j x) / R

def modalParts (R α : ℝ) (n : ℤ) : Set ℝ := Complex.re '' {s | Eigen R α n s}
def m (R α : ℝ) (n : ℤ) : ℝ := sSup (modalParts R α n)
def fibreBounds (R : ℝ) : Set ℝ := {b | ∃ α n, b = m R α n}
def M (R : ℝ) : ℝ := sSup (fibreBounds R)

abbrev Point := Fin 3 → ℝ
abbrev Vector3 := EuclideanSpace ℂ (Fin 3)
def pipe : Set Point := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
def baseFlow (x : Point) : Vector3 :=
  EuclideanSpace.single 2 ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ)

inductive Pipe
  | infinite
  | periodic (L : ℝ) (positive : 0 < L)

def Pipe.cell : Pipe → Set Point
  | .infinite => pipe
  | .periodic L _ => {x ∈ pipe | x 2 ∈ Set.Ico 0 L}

def Pipe.μ (P : Pipe) : Measure Point := volume.restrict P.cell
abbrev Velocity (P : Pipe) := Lp Vector3 2 P.μ

/-- Scalar tests reach the wall. In the periodic case integrals are over
one cell, with smooth periodic tests across its axial ends. -/
def Test (P : Pipe) (φ : Point → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ match P with
    | .infinite => HasCompactSupport φ
    | .periodic L _ => Function.Periodic φ (Pi.single 2 L)

def partialD (i : Fin 3) (φ : Point → ℂ) (x : Point) : ℂ :=
  fderiv ℝ φ x (Pi.single i 1)

/-- Gradients of H¹ potentials on the pipe. The tests are periodic
across the ends of a cell, and have support away from the wall. -/
def Gradient {P : Pipe} (g : Velocity P) : Prop :=
  ∃ f : Lp ℂ 2 P.μ, ∀ φ, Test P φ → tsupport φ ⊆ pipe → ∀ i : Fin 3,
    (∫ x, φ x * g x i ∂P.μ) = -∫ x, partialD i φ x * f x ∂P.μ

/-- Orthogonality to H¹ gradients expresses weak incompressibility
and zero normal trace. -/
def Solenoidal {P : Pipe} (u : Velocity P) : Prop :=
  ∀ g : Velocity P, Gradient g → inner ℂ g u = 0

/-- A weak vector derivative. Testing across the wall (when `wall` is
true) differentiates the zero extension and enforces zero trace. -/
def WeakD {P : Pipe} (wall : Prop) (i : Fin 3) (u v : Velocity P) : Prop :=
  ∀ φ, Test P φ → (wall ∨ tsupport φ ⊆ pipe) → ∀ j : Fin 3,
    (∫ x, φ x * v x j ∂P.μ) = -∫ x, partialD i φ x * u x j ∂P.μ

/-- Graph of Pσ (R⁻¹ Δu − V ∂z u + 2(x u₁ + y u₂)e_z).
The first and second weak derivatives are in L². Testing the last
equality on solenoidal fields implements the Leray projection. -/
def Generator {P : Pipe} (R : ℝ) (u g : Velocity P) : Prop :=
  Solenoidal u ∧ Solenoidal g ∧
  ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
    (∀ i, WeakD True i u (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
    ∀ v : Velocity P, Solenoidal v →
      (∫ x, inner ℂ (v x) (g x) ∂P.μ) =
      ∫ x, inner ℂ (v x)
        ((R⁻¹ : ℝ) • (∑ i, dd i i x) - (baseFlow x 2) • d 2 x +
          EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * u x 0 + (x 1 : ℂ) * u x 1))) ∂P.μ

/-- Integrated Cauchy problem, including the domain condition on the
time primitive. The datum itself need not satisfy no slip. -/
def Mild {P : Pipe} (R : ℝ) (u₀ : Velocity P) (u : ℝ≥0 → Velocity P) : Prop :=
  Continuous u ∧ u 0 = u₀ ∧ (∀ t, Solenoidal (u t)) ∧
    ∀ t : ℝ≥0, Generator R (∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal) (u t - u₀)

def Decay (R C : ℝ) (P : Pipe) : Prop :=
  ∀ u₀ : Velocity P, Solenoidal u₀ →
    (∃! u, Mild R u₀ u) ∧ ∀ u, Mild R u₀ u → ∀ t : ℝ≥0,
      ‖u t‖ ≤ C * Real.exp (M R * (t : ℝ) / 2) * ‖u₀‖

/-- The same finite constant works for all periods and the line. -/
def LinearStability : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ α n, IsGreatest (modalParts R α n) (m R α n)) ∧
    IsLUB (fibreBounds R) (M R) ∧ M R < 0 ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P, Decay R C P

end Pipeflow
