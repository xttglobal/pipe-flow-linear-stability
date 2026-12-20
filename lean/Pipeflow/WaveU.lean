/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem

namespace Pipeflow
open Set
open scoped ContDiff

/-- The two Euler derivatives of U, using the pressure equation on the open radius. -/
theorem waveULaws {n : ℕ} {l κ c : ℝ} {W Q : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ W) (hq : ContDiff ℝ ∞ Q)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, euler (euler Q) r =
      waveN n l ((r:ℂ)^2) * Q r + 4*Complex.I*κ*(r:ℂ)^2*W r) :
    ∀ r ∈ Ioo (0:ℝ) 1,
      let x := (r:ℂ)^2
      let N := waveN n l x
      let V := waveV κ c x
      euler (waveU κ c W Q) r = V*euler W r + 2*Complex.I*κ*x*W r + N*Q r ∧
      euler (euler (waveU κ c W Q)) r = V*euler (euler W) r +
        4*Complex.I*κ*x*W r + 2*(l:ℂ)^2*x*Q r + N*euler Q r := by
  have dx (r : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^2) (2 * (r:ℂ)) r := by
    have dr : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 r := by
      simpa using (hasDerivAt_id' r).ofReal_comp
    simpa only [sq, one_mul, mul_one, two_mul] using dr.fun_mul dr
  have dv (r : ℝ) : HasDerivAt (fun t : ℝ => waveV κ c ((t:ℂ)^2))
      (Complex.I * κ * (-(2 * (r:ℂ)))) r :=
    (((dx r).const_sub 1).sub_const (c:ℂ)).const_mul (Complex.I * κ)
  have dw := (contDiff_infty_iff_deriv.mp hw).1
  have dq := (contDiff_infty_iff_deriv.mp hq).1
  have dew := (contDiff_infty_iff_deriv.mp (euler_smooth hw)).1
  have deq := (contDiff_infty_iff_deriv.mp (euler_smooth hq)).1
  have first (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      euler (waveU κ c W Q) r = waveV κ c ((r:ℂ)^2)*euler W r +
        2*Complex.I*κ*(r:ℂ)^2*W r + waveN n l ((r:ℂ)^2)*Q r := by
    have du := ((dv r).mul (dw r).hasDerivAt).add (deq r).hasDerivAt
    have h := hd r hr
    rw [euler] at h
    rw [euler, show deriv (waveU κ c W Q) r = _ from du.deriv, mul_add, h, euler]
    ring
  intro r hr
  refine ⟨first r hr, ?_⟩
  have dn : HasDerivAt (fun t : ℝ => waveN n l ((t:ℂ)^2)) ((l:ℂ)^2 * (2 * (r:ℂ))) r :=
    ((dx r).const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  have d₁ := (dv r).mul (dew r).hasDerivAt
  have d₂ := ((dx r).const_mul (2*Complex.I*κ)).mul (dw r).hasDerivAt
  have d₃ := dn.mul (dq r).hasDerivAt
  have ddu := ((d₁.add d₂).add d₃).congr_of_eventuallyEq (f₁ := euler (waveU κ c W Q))
    (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) first)
  rw [euler, ddu.deriv]
  unfold euler
  ring

end Pipeflow
