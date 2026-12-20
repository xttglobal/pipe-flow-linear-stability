/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ScalarFlux
import Pipeflow.AngularForce
import Pipeflow.PressureWork

namespace Pipeflow
open Set
open scoped ContDiff ComplexConjugate

lemma fluxContinuous {B : ℝ → ℝ} {f : ℝ → ℂ} (hb : DiscBarrier B) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (energyFlux B f) (Icc 0 1) := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2.continuous
  exact (((Complex.continuous_ofReal.mul hdf).continuousOn.sub
    ((Complex.continuous_ofReal.comp_continuousOn' hb.1).mul hf.continuous.continuousOn))).mul
      (Complex.continuous_conj.comp hf.continuous).continuousOn

theorem fluxEnds {R : ℝ} {u v w p : ℝ → ℂ} {B : ℝ → ℝ}
    (hb : DiscBarrier B) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p) (hu1 : u 1 = 0) (hv1 : v 1 = 0) (hw1 : w 1 = 0) :
    ContinuousOn (modeFlux R B u v w p) (Icc 0 1) ∧ modeFlux R B u v w p 0 = modeFlux R B u v w p 1 := by
  constructor
  · exact (((fluxContinuous hb hu).add (fluxContinuous hb hv)).add (fluxContinuous hb hw)).sub
      (((continuous_const.mul Complex.continuous_ofReal).mul hp.continuous).mul
        (Complex.continuous_conj.comp hu.continuous)).continuousOn
  · simp [modeFlux, energyFlux, hb.2.1, hu1, hv1, hw1]

theorem modeEnds {R a : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} {B : ℝ → ℝ}
    (hb : DiscBarrier B) (he : ModeEquations R a n s u v w p)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p) :
    ContinuousOn (modeFlux R B u v w p) (Icc 0 1) ∧ modeFlux R B u v w p 0 = modeFlux R B u v w p 1 := by
  obtain ⟨_, _, _, _, hu1, hv1, hw1, _⟩ := he
  exact fluxEnds hb hu hv hw hp hu1 hv1 hw1

/-- The real and imaginary parts of the same flux control both coordinates
of a possible eigenvalue. No inverse-radius integral occurs. -/
theorem modeDerivative {R a : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} {B : ℝ → ℝ}
    (hR : 0 < R) (hb : DiscBarrier B) (he : ModeEquations R a n s u v w p)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℂ, HasDerivAt (modeFlux R B u v w p) d r ∧
      (dissipation a n + R*s.re) * (r * modeMass (u r) (v r) (w r)) -
        R * (2*r^2*(u r * conj (w r)).re) ≤ d.re ∧
      d.im = R*r*((s.im + a*profile r)*modeMass (u r) (v r) (w r) -
        (2*(r:ℂ)*u r*conj (w r)).im) := by
  obtain ⟨eu, hu', du⟩ := scalarFlux hb hu hr
  obtain ⟨ev, hv', dv⟩ := scalarFlux hb hv hr
  obtain ⟨ew, hw', dw⟩ := scalarFlux hb hw hr
  obtain ⟨E, hE, heq⟩ := angularForce a n (u r) (v r) (w r) hr
  have dp := pressureWork hR he hu hp hr
  dsimp only at dp
  rw [heq] at dp
  let M := modeMass (u r) (v r) (w r)
  let d : ℂ := ((eu+ev+ew+E+r*a^2*M : ℝ) : ℂ) +
    (R:ℂ) * r * ((s + Complex.I * a * profile r) * M - 2 * r * u r * conj (w r))
  refine ⟨d, (((du.add dv).add dw).sub dp).congr_deriv ?_, ?_, ?_⟩
  · unfold d M
    push_cast
    ring
  · have hmass : 578/100*r*M ≤ eu+ev+ew := by
      unfold M modeMass
      linarith only [hu', hv', hw']
    change (dissipation a n + R*s.re)*(r*M) - _ ≤ _
    unfold d
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    change r * (dissipation a n - a^2 - 578/100) * M ≤ E at hE
    linarith only [hE, hmass]
  · unfold d
    simp only [M, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]

end Pipeflow
