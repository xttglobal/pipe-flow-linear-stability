/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FluxBound
import Mathlib.Tactic.LinearCombination

/-! # Pair the first row with Y. Add the radial drift boundary term. -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

def firstFlux (n : ℕ) (l : ℝ) (Y : ℝ → ℂ) (r : ℝ) :=
  euler Y r * conj (Y r) + (l:ℂ)^2 * waveProd n l Y Y r

def waveForce (n : ℕ) (l κ : ℝ) (Y Ω W : ℝ → ℂ) (r : ℝ) :=
  4*(l:ℂ)^2*(gammaR n l r : ℂ) * waveProd n l Ω Y r -
    4*Complex.I*κ*(gammaR n l r : ℂ) * ((r:ℂ)^2 * (W r * conj (Y r)))

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

lemma firstFlux_ends (hn : 1 ≤ n) (hy : RegularOrder n Y) (h : Y 1 = 0) (l : ℝ) :
    Continuous (firstFlux n l Y) ∧ firstFlux n l Y 0 = firstFlux n l Y 1 := by
  have hc := hy.1.continuous
  exact ⟨(hy.euler.1.continuous.mul hc.star).add
    (continuous_const.mul (waveProd_cont hn l hc hc)), by simp [firstFlux, waveProd, hy.zero hn, h]⟩

private lemma firstBase (hm : SixMode n l κ c Y Ω W) (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (fun t => euler Y t * conj (Y t))
      ((yEnergy n l Y r : ℂ) + waveV κ c ((r:ℂ)^2)*(radMass Y r : ℂ) -
       2*(l:ℂ)^2*(r:ℂ)^2*shearP n l Y r + waveForce n l κ Y Ω W r) r := by
  refine ((EulerAt.smooth hm.1.euler.1 r).mul (EulerAt.smooth hm.1.1 r).bar).congr ?_
  have hs := hm.2.2.2.2.2.2.1 r hr
  dsimp only [SixRows] at hs
  rw [hs.1, yEnergy, radMass, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.sq_norm, Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj]
  simp only [waveForce, shearP, waveProd, waveRatio, yEnergy, radMass, gammaR_cast,
    Complex.ofReal_add, Complex.ofReal_mul, cast_radialN, waveA,
    Complex.ofReal_pow]
  ring

theorem firstFlux_deriv (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (firstFlux n l Y)
      (((yEnergy n l Y r + 2*l^2*gammaR n l r*weighted n l Y r : ℝ) : ℂ) +
        Complex.I * ((κ*(1-r^2-c)*radMass Y r - 2*l^2*r^2*(shearP n l Y r).im : ℝ) : ℂ)
        + waveForce n l κ Y Ω W r) r := by
  refine ((firstBase hm hr).add ((EulerAt.prodSelf hn hm.1 l r).cmul ((l:ℂ)^2))).congr ?_
  simp only [prodSelf, waveV, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h : ∀ z : ℂ, z - conj z = 2*Complex.I*(z.im:ℂ) := by
    intro z
    apply Complex.ext <;> simp <;> ring
  linear_combination -(l:ℂ)^2*(r:ℂ)^2 * h (shearP n l Y r)

#print axioms firstFlux_deriv
end Pipeflow
