/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RadialEnergy

/-! # Variational form for the symmetric production term -/

noncomputable section
namespace Pipeflow
open Set ComplexConjugate
open scoped ContDiff

/-- Smooth, no-slip, solenoidal trial fields in cylindrical coordinates. -/
def EnergyTrial (a : ℝ) (n : ℤ) (u v w : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧
  u 1 = 0 ∧ v 1 = 0 ∧ w 1 = 0 ∧
  ∀ r ∈ Ioo (0 : ℝ) 1,
    deriv u r + (u r + Complex.I * n * v r) / r + Complex.I * a * w r = 0

/-- The energy eigenproblem at R = 81, with the pressure retained.
The production in the radial and axial equations is symmetric. -/
def EnergyEigen (a : ℝ) (n : ℤ) (t : ℝ) : Prop :=
  ∃ u v w p : ℝ → ℂ, EnergyTrial a n u v w ∧ ContDiff ℝ ∞ p ∧
    AxisRegular (n+1) (fun r => u r + Complex.I * v r) ∧
    AxisRegular (n-1) (fun r => u r - Complex.I * v r) ∧
    AxisRegular n w ∧ AxisRegular n p ∧
    (∃ r ∈ Ioo (0 : ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1,
      let j := Complex.I * n
      t * u r - r * w r + deriv p r =
        (radialLap a n u r - (u r + 2 * j * v r) / (r : ℂ)^2) / 81 ∧
      t * v r + j * p r / r =
        (radialLap a n v r - (v r - 2 * j * u r) / (r : ℂ)^2) / 81 ∧
      t * w r - r * u r + Complex.I * a * p r = radialLap a n w r / 81

/-- Squared angular derivative, including rotation of the cylindrical frame. -/
def angularCost (n : ℤ) (u v w : ℂ) : ℝ :=
  modeMass (Complex.I * n * u - v) (Complex.I * n * v + u) (Complex.I * n * w)

/-- Radial density of the Dirichlet integral. -/
def viscousCost (a : ℝ) (n : ℤ) (u v w : ℝ → ℂ) (r : ℝ) : ℝ :=
  r * modeMass (deriv u r) (deriv v r) (deriv w r) +
    angularCost n (u r) (v r) (w r) / r + a^2 * r * modeMass (u r) (v r) (w r)

/-- Density of 81 times the quadratic form of t minus the energy operator. -/
def energyCost (a : ℝ) (n : ℤ) (t : ℝ) (u v w : ℝ → ℂ) (r : ℝ) : ℝ :=
  viscousCost a n u v w r + 81 * (t * r * modeMass (u r) (v r) (w r) -
    2*r^2*(u r * conj (w r)).re)

namespace EnergyMargin
variable {a R t : ℝ} {n : ℤ} {u v w p : ℝ → ℂ}

lemma viscous_nonneg (a : ℝ) (n : ℤ) (u v w : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ viscousCost a n u v w r :=
  add_nonneg (add_nonneg (mul_nonneg hr (massNonneg _ _ _))
    (div_nonneg (massNonneg _ _ _) hr)) (mul_nonneg (mul_nonneg (sq_nonneg _) hr) (massNonneg _ _ _))

lemma production_le (u v w : ℂ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    2*r^2*(u * conj w).re ≤ r*modeMass u v w := by
  have h := mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (shearBound u v w hr)) hr.1.le
  rw [mul_assoc (2*(r:ℂ)), Complex.mul_re, Complex.mul_re, Complex.mul_im] at h
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero] at h
  linarith only [h]

lemma angular_eq (n : ℤ) (u v w : ℂ) :
    (((n:ℂ)^2+1)*u + 2*Complex.I*n*v) * conj u +
      (((n:ℂ)^2+1)*v - 2*Complex.I*n*u) * conj v + (n:ℂ)^2*w*conj w =
      (angularCost n u v w : ℂ) := by
  simp only [angularCost, modeMass, Complex.ofReal_add, ← Complex.mul_conj]
  simp only [map_add, map_sub, map_mul, map_intCast, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

def work (R : ℝ) (u v w p : ℝ → ℂ) (r : ℝ) : ℝ :=
  (modeFlux R (fun _ => 0) u v w p r).re

lemma work_ends (R : ℝ) (h : EnergyTrial a n u v w) (hp : ContDiff ℝ ∞ p) :
    ContinuousOn (work R u v w p) (Icc 0 1) ∧ work R u v w p 0 = work R u v w p 1 := by
  obtain ⟨hu,hv,hw,hu1,hv1,hw1,_⟩ := h
  have hc (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : Continuous (energyFlux (fun _ => 0) f) :=
    ((Complex.continuous_ofReal.mul (contDiff_infty_iff_deriv.mp hf).2.continuous).sub
      (continuous_const.mul hf.continuous)).mul (Complex.continuous_conj.comp hf.continuous)
  refine ⟨(Complex.continuous_re.comp ((((hc u hu).add (hc v hv)).add (hc w hw)).sub
      (((continuous_const.mul Complex.continuous_ofReal).mul hp.continuous).mul
        (Complex.continuous_conj.comp hu.continuous)))).continuousOn, ?_⟩
  simp [work, modeFlux, energyFlux, hu1, hv1, hw1]

def second (r : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((r:ℂ)*deriv (deriv f) r + deriv f r) * conj (f r)

private lemma scalar_work {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (energyFlux (fun _ => 0) f)
      (second r f + (r:ℂ)*Complex.normSq (deriv f r)) r := by
  obtain ⟨df,hf'⟩ := contDiff_infty_iff_deriv.mp hf
  have dc : HasDerivAt (fun s => conj (f s)) (conj (deriv f r)) r := (df r).hasDerivAt.star
  have dd := (contDiff_infty_iff_deriv.mp hf').1 r
  unfold energyFlux
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  refine (((hasDerivAt_id' r).ofReal_comp.mul dd.hasDerivAt).mul dc).congr_deriv ?_
  simp only [second, Pi.mul_apply, Complex.ofReal_one, ← Complex.mul_conj]
  ring

lemma work_deriv (h : EnergyTrial a n u v w) {r : ℝ} {z : ℂ}
    (dp : HasDerivAt (fun s : ℝ => (R:ℂ) * s * p s * conj (u s))
      (second r u + second r v + second r w - (angularCost n (u r) (v r) (w r) : ℂ) / r -
        (r:ℂ) * a^2 * modeMass (u r) (v r) (w r) - z) r) :
    HasDerivAt (work R u v w p) (viscousCost a n u v w r + z.re) r := by
  have d := ((((scalar_work h.1 r).add (scalar_work h.2.1 r)).add
    (scalar_work h.2.2.1 r)).sub dp)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r d).congr_deriv ?_
  rw [Complex.reCLM_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_im, ← Complex.ofReal_pow,
    zero_mul, mul_zero, sub_zero, add_zero, viscousCost, modeMass]
  ring

lemma flow_work {s : ℂ} (hR : 0 < R) (h : ModeEquations R a n s u v w p)
    (ht : EnergyTrial a n u v w) (hp : ContDiff ℝ ∞ p) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (work R u v w p)
      (viscousCost a n u v w r + R * (s.re * r * modeMass (u r) (v r) (w r) -
        2*r^2*(u r * conj (w r)).re)) r := by
  have dp := pressureWork hR h ht.1 hp hr
  dsimp only at dp
  rw [angular_eq] at dp
  refine (work_deriv ht dp).congr_deriv ?_
  rw [mul_assoc (2*(r:ℂ))]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, add_zero, sub_zero, zero_add]
  ring

end EnergyMargin
end Pipeflow
