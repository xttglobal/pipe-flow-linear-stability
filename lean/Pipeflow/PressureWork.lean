/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Pipeflow
open Set
open scoped ContDiff ComplexConjugate

-- Weight one component of the momentum equation by R r.
private theorem weightedComponent {R a r : ℝ} {n : ℤ} {f : ℝ → ℂ} {Y c : ℂ}
    (hR : 0 < R) (hr : 0 < r)
    (h : Y = (radialLap a n f r - c / (r : ℂ)^2) / R) :
    (R : ℂ) * r * Y = ((r : ℂ) * deriv (deriv f) r + deriv f r) -
      ((n : ℂ)^2 * f r + c) / r - (r : ℂ) * (a : ℂ)^2 * f r := by
  have hR' := Complex.ofReal_ne_zero.mpr hR.ne'
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [h, radialLap]
  field_simp
  ring

-- Conjugating the divergence condition converts the product rule into pressure work.
private theorem pressureTerms {r d x y z j k : ℂ} (R p q : ℂ) (hr : r ≠ 0)
    (hd : d + (x + -(j * y)) / r + -(k * z) = 0) :
    (R * p + R * r * q) * x + R * r * p * d =
      R * r * (q * x + j * p / r * y + k * p * z) := by
  rw [show d = -((x + -(j * y)) / r) + k * z by linear_combination hd]
  field_simp
  ring

/-- The derivative of the pressure flux in the radial energy balance. -/
theorem pressureWork {R a : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} (hR : 0 < R)
    (he : ModeEquations R a n s u v w p) (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    let T := fun f : ℝ → ℂ => ((r:ℂ)*deriv (deriv f) r + deriv f r) * conj (f r)
    let E := ((((n:ℂ)^2+1)*u r + 2*Complex.I*n*v r) * conj (u r) +
      (((n:ℂ)^2+1)*v r - 2*Complex.I*n*u r) * conj (v r) + (n:ℂ)^2*w r*conj (w r)) / r
    HasDerivAt (fun t : ℝ => (R:ℂ) * t * p t * conj (u t))
      (T u + T v + T w - E - (r:ℂ) * a^2 * modeMass (u r) (v r) (w r) -
       (R:ℂ) * r * ((s + Complex.I * a * profile r) * modeMass (u r) (v r) (w r) -
         2 * r * u r * conj (w r))) r := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := he
  obtain ⟨hd, h₁, h₂, h₃⟩ := h r hr
  have e₁ := weightedComponent hR hr.1 h₁
  have e₂ := weightedComponent hR hr.1 h₂
  have e₃ := weightedComponent (f := w) (n := n) (a := a) (c := 0) hR hr.1
    (Y := (s + Complex.I * a * profile r) * w r - 2 * r * u r + Complex.I * a * p r)
    (by simpa only [zero_div, sub_zero] using h₃)
  have hc := congrArg (conj : ℂ → ℂ) hd
  simp only [map_add, map_mul, map_div₀, map_intCast, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, map_zero] at hc
  have du : HasDerivAt (fun t => conj (u t)) (conj (deriv u r)) r :=
    ((contDiff_infty_iff_deriv.mp hu).1 r).hasDerivAt.star
  have dp := ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt
  have dr := (hasDerivAt_id' r).ofReal_comp.const_mul (R : ℂ)
  refine ((dr.mul dp).mul du).congr_deriv ?_
  simp only [Pi.mul_apply, Complex.ofReal_one, mul_one, modeMass, Complex.ofReal_add,
    ← Complex.mul_conj]
  rw [pressureTerms _ _ _ (Complex.ofReal_ne_zero.mpr hr.1.ne') hc]
  simp only [div_eq_mul_inv] at e₁ e₂ e₃ ⊢
  linear_combination conj (u r) * e₁ + conj (v r) * e₂ + conj (w r) * e₃

#print axioms pressureWork

end Pipeflow
