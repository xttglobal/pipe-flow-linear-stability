/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Tactic.LinearCombination

namespace Pipeflow
open Set
open scoped ContDiff

private lemma pressureSq (r : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)^2) (2 * (r : ℂ)) r := by
  have d := (hasDerivAt_id' r).ofReal_comp
  simp only [sq]
  refine (d.mul d).congr_deriv ?_
  rw [Complex.ofReal_one, one_mul, mul_one, two_mul]

/-- The first derivative of the divergence and the radial equation give
a relation in which the two terms involving the undifferentiated H cancel. -/
private lemma pressureFirst {n : ℕ} {l κ c : ℝ} {W A H Q : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H) (hs : WaveSystem n l κ c W A H Q) :
    ∀ r ∈ Ioo (0:ℝ) 1, euler A r + (r:ℂ)^2 * (euler H r + euler Q r) +
      (waveN n l ((r:ℂ)^2) + (r:ℂ)^2 * waveV κ c ((r:ℂ)^2)) * W r = 0 := by
  intro r hr
  have da := (ha.differentiable (by simp) r).hasDerivAt
  have dh := (hh.differentiable (by simp) r).hasDerivAt
  have dw : HasDerivAt (euler W)
      (-deriv A r - (2 * (r:ℂ) * H r + (r:ℂ)^2 * deriv H r)) r := by
    apply (da.neg.sub ((pressureSq r).mul dh)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using (hs t ht).1
  have h := (hs r hr).2.1
  rw [euler, dw.deriv] at h
  unfold euler at h ⊢
  linear_combination -h

/-- The pressure equation follows by differentiating the first-order relation
and using the angular and axial equations. -/
theorem wavePressure {n : ℕ} {l κ c : ℝ} {W A H Q : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ W) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H) (hq : ContDiff ℝ ∞ Q)
    (hs : WaveSystem n l κ c W A H Q) :
    ∀ r ∈ Ioo (0:ℝ) 1, euler (euler Q) r =
      waveN n l ((r:ℂ)^2) * Q r + 4*Complex.I*κ*(r:ℂ)^2*W r := by
  intro r hr
  have dx := pressureSq r
  have dn := (dx.const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  have dv := ((dx.const_sub 1).sub_const (c:ℂ)).const_mul (Complex.I * κ)
  have dw := (hw.differentiable (by simp) r).hasDerivAt
  have da := ((euler_smooth ha).differentiable (by simp) r).hasDerivAt
  have dh := ((euler_smooth hh).differentiable (by simp) r).hasDerivAt
  have dq := ((euler_smooth hq).differentiable (by simp) r).hasDerivAt
  have df := (da.add (dx.mul (dh.add dq))).add ((dn.add (dx.mul dv)).mul dw)
  have hf := pressureFirst ha hh hs
  have hz := df.unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun t ht => hf t ht))
  simp only [Pi.add_apply, Pi.mul_apply] at hz
  let x := (r:ℂ)^2
  have hd : euler (euler A) r + 2*x*(euler H r + euler Q r) +
      x * (euler (euler H) r + euler (euler Q) r) +
      (2*(l:ℂ)^2*x + 2*x*waveV κ c x - 2*Complex.I*κ*x^2)*W r +
      (waveN n l x + x*waveV κ c x)*euler W r = 0 := by
    unfold x waveN waveV
    unfold euler at hz ⊢
    linear_combination (r:ℂ) * hz
  obtain ⟨hW, _, hA, hH⟩ := hs r hr
  rw [hA, hH, hW] at hd
  have h := hf r hr
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.1.ne'))
  unfold x at hd
  unfold waveN at hd h ⊢
  linear_combination hd - 2 * h

#print axioms wavePressure

end Pipeflow
