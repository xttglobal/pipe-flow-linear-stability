/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The regular radial profile in the squared radius -/

noncomputable section
namespace Pipeflow
open Set
open scoped ContDiff

def radialLift (g : ℝ → ℂ) (x : ℝ) : ℂ := Real.sqrt x * g x

def radialFlux (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.sqrt x * (g x / 2 + x * deriv g x)

def radialOp (L : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  4 * (x : ℂ) * deriv (deriv g) x + 8 * deriv g x - L * g x

/-- The lift and its flux vanish continuously at the axis. Their differential
equations only require differentiating the square root at positive radii. -/
theorem radialFluxLaws {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (L : ℝ) :
    Continuous (radialLift g) ∧ Continuous (radialFlux g) ∧ radialLift g 0 = 0 ∧
    radialFlux g 0 = 0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (radialLift g) (radialFlux g x / x) x ∧
      HasDerivAt (radialFlux g) (((1 / (x : ℂ) + L) * radialLift g x +
        radialLift (radialOp L g) x) / 4) x := by
  have hs := Complex.continuous_ofReal.comp Real.continuous_sqrt
  obtain ⟨hd, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  refine ⟨hs.mul hg.continuous, hs.mul ((hg.continuous.div_const 2).add
    (Complex.continuous_ofReal.mul hg'.continuous)), by simp [radialLift],
    by simp [radialFlux], ?_⟩
  intro x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hs' : HasDerivAt Real.sqrt (Real.sqrt x / (2 * x)) x := by
    refine (Real.hasDerivAt_sqrt hx.1.ne').congr_deriv ?_
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx.1).ne')
      (mul_ne_zero two_ne_zero hx.1.ne'), one_mul,
      mul_left_comm (Real.sqrt x) 2, ← sq, Real.sq_sqrt hx.1.le]
  have hroot := hs'.ofReal_comp
  have h₁ := (hd x).hasDerivAt
  have h₂ := ((contDiff_infty_iff_deriv.mp hg').1 x).hasDerivAt
  constructor
  · refine (hroot.mul h₁).congr_deriv ?_
    simp only [radialFlux, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
  · have hp := (h₁.div_const 2).add ((hasDerivAt_id' x).ofReal_comp.mul h₂)
    refine (hroot.mul hp).congr_deriv ?_
    simp only [radialLift, radialOp, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring

theorem radialOp_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (L : ℝ) :
    ContDiff ℝ ∞ (radialOp L g) := by
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hg'' := (contDiff_infty_iff_deriv.mp hg').2
  have hx : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (((contDiff_const.mul hx).mul hg'').add (contDiff_const.mul hg')).sub
    (contDiff_const.mul hg)

#print axioms radialFluxLaws
#print axioms radialOp_smooth

end Pipeflow
