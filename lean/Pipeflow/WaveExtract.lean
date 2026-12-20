/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Extracting the Euler equations from a smooth radial mode -/

namespace Pipeflow
open Set
open scoped ContDiff

private theorem eulerScale (a : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    euler (fun r => a * f r) = fun r => a * euler f r := by
  funext r
  rw [euler, deriv_const_mul a ((contDiff_infty_iff_deriv.mp hf).1 r), euler, mul_left_comm]

private theorem eulerRadW {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    euler (radW f) = radW (fun r => f r + euler f r) := by
  funext r
  have d : deriv (radW f) r = f r + euler f r := by
    exact (((hasDerivAt_id' r).ofReal_comp.mul
      ((contDiff_infty_iff_deriv.mp hf).1 r).hasDerivAt).congr_deriv
        (by rw [Complex.ofReal_one, one_mul]; rfl)).deriv
  exact congrArg ((r : ℂ) * ·) d

-- Applying D twice gives D²(rf) = 2D(rf) + r(D²f - f).
private theorem eulerRadW₂ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    euler (euler (radW f)) r =
      2 * euler (radW f) r + (r : ℂ) * (euler (euler f) r - f r) := by
  have hg := euler_smooth hf
  have ha : euler (fun t => f t + euler f t) r = euler f r + euler (euler f) r := by
    rw [euler, deriv_fun_add ((contDiff_infty_iff_deriv.mp hf).1 r)
      ((contDiff_infty_iff_deriv.mp hg).1 r), mul_add]
    rfl
  have hs : ContDiff ℝ ∞ (fun t => f t + euler f t) := hf.add hg
  rw [eulerRadW hf, eulerRadW hs]
  simp only [radW, ha]
  ring

-- Multiply a scalar momentum equation by R r² to recover D²f.
private theorem waveComponent {n : ℕ} {R l c r : ℝ} {f : ℝ → ℂ} {b t : ℂ}
    (hR : 0 < R) (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (h : (-Complex.I * l * c + Complex.I * l * profile r) * f r + b =
      (radialLap l n f r - t / (r : ℂ)^2) / R) :
    euler (euler f) r = (waveN n l ((r : ℂ)^2) + (r : ℂ)^2 * waveV (l*R) c ((r : ℂ)^2)) *
      f r + t + (r : ℂ)^2 * R * b := by
  have hR' := Complex.ofReal_ne_zero.mpr hR.ne'
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz : waveV (l*R) c ((r : ℂ)^2) =
      (R : ℂ) * (-Complex.I * l * c + Complex.I * l * profile r) := by
    simp only [waveV, profile, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
    ring
  have e : (r : ℂ)^2 * R * ((-Complex.I * l * c + Complex.I * l * profile r) * f r + b) =
      (r : ℂ)^2 * deriv (deriv f) r + r * deriv f r - waveN n l ((r : ℂ)^2) * f r - t := by
    rw [h, radialLap, Int.cast_natCast, waveN]
    field_simp
  change euler (radW (deriv f)) r = _
  rw [eulerRadW (contDiff_infty_iff_deriv.mp hf).2, radW, euler, hz]
  linear_combination -e

private theorem waveAngular {n : ℕ} {R r : ℝ} {u v p : ℝ → ℂ} {M : ℂ}
    (hr : 0 < r) (hv : ContDiff ℝ ∞ v)
    (h : euler (euler v) r = M * v r + (v r - 2 * (Complex.I * n) * u r) +
      (r : ℂ)^2 * R * (Complex.I * n * p r / r)) :
    euler (euler (radA n v)) r = 2 * euler (radA n v) r + M * radA n v r +
      2 * (n : ℂ)^2 * radW u r - (n : ℂ)^2 * (r : ℂ)^2 * radP R p r := by
  have ha : radA n v = fun t => Complex.I * n * radW v t := by
    funext t
    rw [radA, radW, mul_assoc (Complex.I * n)]
  have hs : ContDiff ℝ ∞ (radW v) := Complex.ofRealCLM.contDiff.mul hv
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show (r : ℂ)^2 * R * (Complex.I * n * p r / r) =
    (r : ℂ) * R * (Complex.I * n * p r) by field_simp] at h
  rw [ha, eulerScale _ hs, eulerScale _ (euler_smooth hs)]
  dsimp only
  rw [eulerRadW₂ hv, h]
  simp only [radW, radP]
  linear_combination ((n : ℂ)^2 * (r : ℂ)^2 * R * p r - 2 * (n : ℂ)^2 * r * u r) * Complex.I_sq

private theorem waveAxial {R r l : ℝ} {u w p : ℝ → ℂ} {M : ℂ} (hw : ContDiff ℝ ∞ w)
    (h : euler (euler w) r = M * w r +
      (r : ℂ)^2 * R * (-(2 * (r : ℂ) * u r) + Complex.I * l * p r)) :
    euler (euler (radH l w)) r = M * radH l w r - 2 * Complex.I * (l*R : ℝ) *
      (r : ℂ)^2 * radW u r - (l : ℂ)^2 * (r : ℂ)^2 * radP R p r := by
  unfold radH
  rw [eulerScale _ hw, eulerScale _ (euler_smooth hw)]
  dsimp only
  rw [h, radW, radP, Complex.ofReal_mul]
  linear_combination (l : ℂ)^2 * (r : ℂ)^2 * R * p r * Complex.I_sq

/-- The radial mode at speed c satisfies the four Euler equations on the open radius. -/
theorem waveExtract {n : ℕ} {R l c : ℝ} {u v w p : ℝ → ℂ} (hR : 0 < R)
    (he : ModeEquations R l n (-Complex.I * l * c) u v w p)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p) :
    WaveSystem n l (l*R) c (radW u) (radA n v) (radH l w) (radP R p) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := he
  intro r hr
  obtain ⟨hd, h₁, h₂, h₃⟩ := h r hr
  simp only [Int.cast_natCast] at hd h₁ h₂
  have hr' := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hd' : euler (radW u) r = -radA n v r - (r : ℂ)^2 * radH l w r := by
    rw [eulerRadW hu, radW, euler, radA, radH]
    rw [show deriv u r = -((u r + Complex.I * n * v r) / r) - Complex.I * l * w r by
      linear_combination hd]
    field_simp
    ring
  refine ⟨hd', ?_, waveAngular hr.1 hv (waveComponent hR hr.1 hv h₂), waveAxial hw ?_⟩
  · rw [eulerRadW₂ hu, hd', waveComponent hR hr.1 hu h₁]
    unfold radP
    rw [eulerScale _ hp]
    simp only [radA, radW, radH, euler]
    ring
  · have e := waveComponent (n := n) (l := l) (c := c) (t := 0)
      (b := -(2 * (r : ℂ) * u r) + Complex.I * l * p r) hR hr.1 hw
      (by simpa only [zero_div, neg_zero, add_zero, sub_eq_add_neg, add_assoc] using h₃)
    simpa only [add_zero] using e

#print axioms waveExtract

end Pipeflow
