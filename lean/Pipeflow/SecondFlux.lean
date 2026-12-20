/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.OmegaLower

/-! # The Wronskian of Ω + Y and W gives both the production and the speed -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

def gammaR (n : ℕ) (l r : ℝ) := (n:ℝ)^2 / radialN n l r
def shearP (n : ℕ) (l : ℝ) (W : ℝ → ℂ) (r : ℝ) :=
  waveRatio n l W r * conj (W r)

def secondFlux (n : ℕ) (l κ c : ℝ) (Y Ω W : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((waveRatio n l Y r + waveRatio n l Ω r) * conj (W r) -
    (Y r + Ω r) * conj (waveRatio n l W r)) -
  waveV κ c ((r:ℂ)^2) * shearP n l W r -
  Complex.I*κ * waveProd n l W W r

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

lemma prodSelf (n : ℕ) (l : ℝ) (W : ℝ → ℂ) (r : ℝ) :
    waveProd n l W W r = (weighted n l W r : ℂ) := by
  rw [waveProd, weighted, radMass, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.sq_norm, Complex.mul_conj]
  ring

lemma gammaR_cast (n : ℕ) (l r : ℝ) :
    (gammaR n l r : ℂ) = (n:ℂ)^2 / waveN n l ((r:ℂ)^2) := by
  simp only [gammaR, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, cast_radialN]

lemma EulerAt.xOverN (hn : 1 ≤ n) (l r : ℝ) :
    EulerAt (fun t => (t:ℂ)^2 / (radialN n l t : ℂ))
      (2 * (gammaR n l r : ℂ) * ((r:ℂ)^2 / (radialN n l r : ℂ))) r := by
  simp only [cast_radialN, gammaR_cast]
  have h := waveN_ne hn l r
  refine ((EulerAt.radius r).div (EulerAt.N n l r) h).congr ?_
  field_simp
  unfold waveN
  ring

lemma EulerAt.potential (κ c r : ℝ) :
    EulerAt (fun t => waveV κ c ((t:ℂ)^2)) (-2*Complex.I*κ*(r:ℂ)^2) r := by
  refine ((((const 1 r).sub (radius r)).sub (const c r)).cmul (Complex.I*κ)).congr ?_
  ring

lemma EulerAt.prodSelf (hn : 1 ≤ n) (hw : RegularOrder n W) (l r : ℝ) :
    EulerAt (waveProd n l W W)
      (2*(gammaR n l r : ℂ)*waveProd n l W W r +
        (r:ℂ)^2*(shearP n l W r + conj (shearP n l W r))) r := by
  have h := EulerAt.smooth hw.1 r
  refine ((EulerAt.xOverN hn l r).mul (h.mul h.bar)).congr ?_
  simp only [shearP, waveRatio, waveProd, map_mul, map_div₀, Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

private lemma sumRatio (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (fun t => waveRatio n l Y t + waveRatio n l Ω t)
      (Y r + Ω r + (r:ℂ)^2 / (radialN n l r : ℂ) *
        (waveV κ c ((r:ℂ)^2)*Ω r + 4*Complex.I*κ*(gammaR n l r : ℂ)*W r)) r := by
  have hs := hm.2.2.2.2.2.2.1 r hr
  have hd := (EulerAt.smooth hm.1.euler.1 r).add (EulerAt.smooth hm.2.1.euler.1 r)
  simp only [waveRatio, ← add_div, cast_radialN, gammaR_cast]
  refine EulerAt.ratio (l := l) hn hd ?_
  dsimp only [SixRows] at hs
  rw [hs.1, hs.2.1, mul_add (waveN _ _ _) (_+_), ← mul_assoc (waveN _ _ _) (_ / _) _,
    mul_div_cancel₀ _ (waveN_ne hn l r)]
  ring

private lemma wronskian (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (fun t => (waveRatio n l Y t + waveRatio n l Ω t)*conj (W t) -
      (Y t + Ω t)*conj (waveRatio n l W t))
      (waveV κ c ((r:ℂ)^2)*waveProd n l Ω W r +
        4*Complex.I*κ*(gammaR n l r : ℂ)*waveProd n l W W r -
        waveProd n l Ω Ω r - waveProd n l Y Ω r) r := by
  have hw := EulerAt.smooth hm.2.2.1.1 r
  have h := (EulerAt.smooth hm.1.1 r).add (EulerAt.smooth hm.2.1.1 r)
  refine (((sumRatio hn hm hr).mul hw.bar).sub (h.mul (thirdRatio hn hm hr).bar)).congr ?_
  simp only [waveProd, waveRatio, map_add, map_mul, map_div₀, map_pow, Complex.conj_ofReal]
  ring

theorem secondFlux_deriv (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (secondFlux n l κ c Y Ω W)
      (Complex.I*κ * (((c-1+r^2 : ℝ) : ℂ) * (wEnergy n l W r : ℂ) +
        2 * (gammaR n l r : ℂ) * (weighted n l W r : ℂ) +
        (r:ℂ)^2 * (shearP n l W r - conj (shearP n l W r))) -
        (weighted n l Ω r : ℂ) - waveProd n l Y Ω r) r := by
  have h := (wronskian hn hm hr).sub ((EulerAt.potential κ c r).mul (thirdFlux hn hm hr))
  refine (h.sub ((EulerAt.prodSelf hn hm.2.2.1 l r).cmul (Complex.I*κ))).congr ?_
  simp only [prodSelf, waveV, shearP, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow]
  ring

#print axioms secondFlux_deriv
end Pipeflow
