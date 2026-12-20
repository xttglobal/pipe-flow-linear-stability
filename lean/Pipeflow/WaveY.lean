/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

namespace Pipeflow
open Set
open scoped ContDiff

private theorem waveYDen {n : ℕ} (hn : 1 ≤ n) (l r : ℝ) :
    waveN n l ((r:ℂ)^2) ≠ 0 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp := add_pos_of_pos_of_nonneg (pow_pos hn' 2) (mul_nonneg (sq_nonneg l) (sq_nonneg r))
  simpa only [waveN, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr hp.ne'

private theorem waveYSquare (r : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^2) (2*(r:ℂ)) r := by
  simpa using (hasDerivAt_id' r).ofReal_comp.fun_pow 2

private theorem waveYDerivA {n : ℕ} (hn : 1 ≤ n) (l r : ℝ) :
    HasDerivAt (fun t : ℝ => waveA n l ((t:ℂ)^2))
      (-(r:ℂ) * waveA n l ((r:ℂ)^2)^2) r := by
  have dN : HasDerivAt (fun t : ℝ => waveN n l ((t:ℂ)^2)) ((l:ℂ)^2 * (2*r)) r :=
    ((waveYSquare r).const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  refine ((hasDerivAt_const r (2*(l:ℂ)^2)).fun_div dN (waveYDen hn l r)).congr_deriv ?_
  simp only [waveA, div_pow]
  ring

private theorem waveYDerivScaledA {n : ℕ} (hn : 1 ≤ n) (l r : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^2 * waveA n l ((t:ℂ)^2))
      (2*(r:ℂ) * waveA n l ((r:ℂ)^2) * ((n:ℂ)^2 / waveN n l ((r:ℂ)^2))) r := by
  refine ((waveYSquare r).fun_mul (waveYDerivA hn l r)).congr_deriv ?_
  unfold waveA
  field_simp [waveYDen hn l r]
  unfold waveN
  ring

/-- The equation for W cancels the derivative of the coefficient in Y. -/
theorem waveYLaws {n : ℕ} {l : ℝ} {W H Ω : ℝ → ℂ} (hn : 1 ≤ n)
    (hw : ContDiff ℝ ∞ W) (hh : ContDiff ℝ ∞ H) (ho : ContDiff ℝ ∞ Ω)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, let x := (r:ℂ)^2
      euler (euler W) r = waveN n l x*W r + x*waveA n l x*euler W r + x*Ω r) :
    ∀ r ∈ Ioo (0:ℝ) 1,
      let x := (r:ℂ)^2
      let a := x*waveA n l x
      let γ := (n:ℂ)^2 / waveN n l x
      euler (waveY n l W H) r = 2*euler H r + 2*(l:ℂ)^2*W r + a*Ω r ∧
      euler (euler (waveY n l W H)) r =
        2*euler (euler H) r + 2*(l:ℂ)^2*euler W r + 2*a*γ*Ω r + a*euler Ω r := by
  have hfirst (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      euler (waveY n l W H) r =
        2*euler H r + 2*(l:ℂ)^2*W r + (r:ℂ)^2*waveA n l ((r:ℂ)^2)*Ω r := by
    have dH := ((contDiff_infty_iff_deriv.mp hh).1 r).hasDerivAt
    have dW := ((contDiff_infty_iff_deriv.mp (euler_smooth hw)).1 r).hasDerivAt
    have dY := (dH.const_mul 2).fun_add ((waveYDerivA hn l r).fun_mul dW)
    have hAN : waveA n l ((r:ℂ)^2) * waveN n l ((r:ℂ)^2) = 2*(l:ℂ)^2 :=
      div_mul_cancel₀ _ (waveYDen hn l r)
    calc
      _ = 2*euler H r - (r:ℂ)^2*waveA n l ((r:ℂ)^2)^2*euler W r +
          waveA n l ((r:ℂ)^2)*euler (euler W) r := by
        rw [euler]
        unfold waveY
        rw [dY.deriv]
        simp only [euler]
        ring
      _ = _ := by rw [hd r hr, ← hAN]; ring
  intro r hr
  refine ⟨hfirst r hr, ?_⟩
  have dH := ((contDiff_infty_iff_deriv.mp (euler_smooth hh)).1 r).hasDerivAt
  have dW := ((contDiff_infty_iff_deriv.mp hw).1 r).hasDerivAt
  have dΩ := ((contDiff_infty_iff_deriv.mp ho).1 r).hasDerivAt
  have d := ((dH.const_mul 2).fun_add (dW.const_mul (2*(l:ℂ)^2))).fun_add
    ((waveYDerivScaledA hn l r).fun_mul dΩ)
  have dY := d.congr_of_eventuallyEq (f₁ := euler (waveY n l W H))
    (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) hfirst)
  rw [euler, dY.deriv]
  simp only [euler]
  ring

#print axioms waveYLaws

end Pipeflow
