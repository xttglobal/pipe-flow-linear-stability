/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # The Euler derivative in the original radius -/
noncomputable section
namespace Pipeflow
open Set
open scoped ContDiff

def euler (f : ℝ → ℂ) (r : ℝ) : ℂ := (r:ℂ) * deriv f r

/-- The radial factor after removing rⁿ need only be smooth in r. -/
def RegularOrder (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧
    ∀ r ∈ Icc (0:ℝ) 1, f r = (r:ℂ)^n * g r

lemma euler_smooth {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (euler f) :=
  Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp h).2

/-- Parameters at x = r² are complex to permit continuation off the radius. -/
def waveN (n : ℕ) (l : ℝ) (x : ℂ) : ℂ := (n:ℂ)^2 + (l:ℂ)^2*x
def waveV (κ c : ℝ) (x : ℂ) : ℂ := Complex.I * κ * (1-x-c)
def waveA (n : ℕ) (l : ℝ) (x : ℂ) : ℂ := 2*(l:ℂ)^2 / waveN n l x

def radW (u : ℝ → ℂ) (r : ℝ) : ℂ := (r:ℂ)*u r
def radA (n : ℕ) (v : ℝ → ℂ) (r : ℝ) : ℂ := Complex.I*n*r*v r
def radH (l : ℝ) (w : ℝ → ℂ) (r : ℝ) : ℂ := Complex.I*l*w r
def radP (R : ℝ) (p : ℝ → ℂ) (r : ℝ) : ℂ := (R:ℂ)*p r

/-- The velocity system with A = inr v, H = il w and Q = R p. -/
def WaveSystem (n : ℕ) (l κ c : ℝ) (W A H Q : ℝ → ℂ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1,
    let x := (r:ℂ)^2
    let N := waveN n l x
    let m := x * waveV κ c x
    euler W r = - A r - x * H r ∧
    euler (euler W) r = (N+m)*W r - 2*x*H r + x*euler Q r ∧
    euler (euler A) r = 2*euler A r + (N+m)*A r + 2*(n:ℂ)^2*W r - (n:ℂ)^2*x*Q r ∧
    euler (euler H) r = (N+m)*H r - 2*Complex.I*κ*x*W r - (l:ℂ)^2*x*Q r

def waveY (n : ℕ) (l : ℝ) (W H : ℝ → ℂ) (r : ℝ) : ℂ :=
  2*H r + waveA n l ((r:ℂ)^2) * euler W r

def waveU (κ c : ℝ) (W Q : ℝ → ℂ) (r : ℝ) : ℂ :=
  waveV κ c ((r:ℂ)^2) * W r + euler Q r

/-- First-order data are the Euler derivatives of the three fields.
The same three expressions apply to complex x along the deformed path. -/
def SixRows (n : ℕ) (l κ c : ℝ) (x Y Ω W Y₁ Ω₁ W₁ Y₂ Ω₂ W₂ : ℂ) : Prop :=
  let N := waveN n l x
  let m := x * waveV κ c x
  let M := N + m
  let a := x * waveA n l x
  let γ := (n:ℂ)^2 / N
  let β := 2*a*γ
  let b := 4*Complex.I*κ*x*γ
  Y₂ = M*Y - a*Y₁ + β*Ω - b*W ∧
  Ω₂ = (M-β)*Ω - m*Y + 2*a*Y₁ + a*Ω₁ + 2*b*W ∧
  W₂ = N*W + a*W₁ + x*Ω

def SixSystem (n : ℕ) (l κ c : ℝ) (Y Ω W : ℝ → ℂ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1, SixRows n l κ c ((r:ℂ)^2) (Y r) (Ω r) (W r)
    (euler Y r) (euler Ω r) (euler W r)
    (euler (euler Y) r) (euler (euler Ω) r) (euler (euler W) r)

end Pipeflow
