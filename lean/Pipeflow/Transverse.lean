/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Pipeflow.ScalarFlux
import Pipeflow.AngularForce
import Pipeflow.PressureWork

namespace Pipeflow
open Set
open scoped ComplexConjugate ContDiff

/-- At zero axial frequency the transverse energy estimate is independent of the axial velocity. -/
theorem transverseDerivative {R : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} {B : ℝ → ℝ}
    (hR : 0 < R) (hb : DiscBarrier B) (he : ModeEquations R 0 n s u v w p)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℂ, HasDerivAt (modeFlux R B u v (fun _ => 0) p) d r ∧
      (dissipation 0 n + R*s.re) * (r * modeMass (u r) (v r) 0) ≤ d.re := by
  obtain ⟨eu, heu, du⟩ := scalarFlux hb hu hr
  obtain ⟨ev, hev, dv⟩ := scalarFlux hb hv hr
  obtain ⟨E, hE, hforce⟩ := angularForce 0 n (u r) (v r) 0 hr
  have dp := pressureWork hR he hu hp hr
  -- The axial momentum equation cancels the axial terms in the pressure identity.
  have hw := (he.2.2.2.2.2.2.2 r hr).2.2.2
  simp only [Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    zero_mul, add_zero, sub_zero] at hw dp hforce
  have hax : (r : ℂ) * deriv (deriv w) r + deriv w r =
      (n : ℂ)^2 * w r / r + (R : ℂ) * r * (s * w r - 2 * r * u r) := by
    have hR' := Complex.ofReal_ne_zero.mpr hR.ne'
    have hr' := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [hw, radialLap]
    simp only [Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    field_simp
    ring
  rw [add_div, hforce, hax] at dp
  have d0 : HasDerivAt (energyFlux B (fun _ => 0)) 0 r := by
    rw [show energyFlux B (fun _ => 0) = (fun _ => 0) by funext t; simp [energyFlux]]
    exact hasDerivAt_const r _
  refine ⟨(eu : ℂ) + ev + E + (R : ℂ) * r * s * modeMass (u r) (v r) 0,
    (((du.add dv).add d0).sub dp).congr_deriv ?_, ?_⟩
  · simp only [modeMass, Complex.normSq_zero, add_zero, Complex.ofReal_add,
      ← Complex.mul_conj, div_eq_mul_inv]
    ring
  · simp only [modeMass, Complex.normSq_zero, add_zero, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hE ⊢
    linarith only [heu, hev, hE]

#print axioms transverseDerivative

end Pipeflow
