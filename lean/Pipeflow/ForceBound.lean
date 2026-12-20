/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FirstFlux

/-! # Pointwise bounds on the forcing and the imaginary drift -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

def forceBound (n : ℕ) (l κ : ℝ) (Y Ω W : ℝ → ℂ) (r : ℝ) :=
  4*κ * Real.sqrt (wEnergy n l W r * radMass Y r) +
  (4*l^2/n) * Real.sqrt (radMass Y r * weighted n l Ω r)

def driftBound (n : ℕ) (l : ℝ) (Y : ℝ → ℂ) (r : ℝ) :=
  (l/n) * Real.sqrt (yEnergy n l Y r * radMass Y r)

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

private lemma forceΩ (hn : 1 ≤ n) (l : ℝ) (Y Ω : ℝ → ℂ) (r : ℝ) :
    ‖4*(l:ℂ)^2*(gammaR n l r : ℂ) * waveProd n l Ω Y r‖ ≤
      (4*l^2/n) * Real.sqrt (radMass Y r * weighted n l Ω r) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hg, hg'⟩ := gammaR_bounds hn l r
  have h : ‖waveProd n l Ω Y r‖ = ‖waveProd n l Y Ω r‖ := by
    rw [waveProd_norm hn, waveProd_norm hn, mul_comm]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_of_nonneg hg, h]
  calc
    _ ≤ 4*l^2 * ‖waveProd n l Y Ω r‖ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hg') (norm_nonneg _)
    _ = 4*l^2/n * ((n:ℝ)*‖waveProd n l Y Ω r‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mixed_le hn l Y Ω r) (by positivity)

private lemma forceW (hn : 1 ≤ n) (hk : 0 < κ) (l : ℝ) (Y W : ℝ → ℂ)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    ‖4*Complex.I*κ*(gammaR n l r : ℂ) * ((r:ℂ)^2 * (W r * conj (Y r)))‖ ≤
      4*κ * Real.sqrt (wEnergy n l W r * radMass Y r) := by
  obtain ⟨hg, hg'⟩ := gammaR_bounds hn l r
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_of_nonneg hk.le, Complex.norm_of_nonneg hg, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_conj]
  refine mul_le_mul (mul_le_of_le_one_right (by positivity) hg') ?_ (by positivity) (by positivity)
  refine Real.le_sqrt_of_sq_le (le_trans ?_
    (mul_le_mul_of_nonneg_right (mass_le_energy hn l W hr) (radMass_nn Y r)))
  unfold radMass
  exact le_of_eq (by ring)

theorem force_le (hn : 1 ≤ n) (hk : 0 < κ) (l : ℝ) (Y Ω W : ℝ → ℂ)
    (hr : r ∈ Ioo (0:ℝ) 1) : ‖waveForce n l κ Y Ω W r‖ ≤ forceBound n l κ Y Ω W r := by
  rw [forceBound, add_comm, waveForce]
  exact (norm_sub_le _ _).trans (add_le_add (forceΩ hn l Y Ω r) (forceW hn hk l Y W hr))

lemma drift_le (hn : 1 ≤ n) (hl : 0 < l) (Y : ℝ → ℂ) (hr : r ∈ Ioo (0:ℝ) 1) :
    |2*l^2*r^2*(shearP n l Y r).im| ≤ driftBound n l Y r := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN := radialN_pos hn l r
  have hr' := hr.1
  have hc : 2*l^2*r^2/radialN n l r ≤ l/n*r := by
    field_simp
    unfold radialN
    linarith only [sq_nonneg ((n:ℝ)-l*r)]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*l^2*r^2)]
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)) ?_
  rw [shearP, waveRatio, norm_mul, Complex.norm_conj, norm_div, Complex.norm_of_nonneg hN.le]
  calc
    _ = 2*l^2*r^2/radialN n l r * (‖euler Y r‖ * ‖Y r‖) := by ring
    _ ≤ l/n*r * (‖euler Y r‖ * ‖Y r‖) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l/n * (‖euler Y r‖ * (r * ‖Y r‖)) := by ring
    _ ≤ driftBound n l Y r := by
      refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hN.le (sq_nonneg _))) (radMass_nn Y r)

#print axioms force_le
#print axioms drift_le
end Pipeflow
