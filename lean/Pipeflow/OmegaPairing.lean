/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FluxBound

/-! # Integrate the second pairing to control the frequency and speed -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

private lemma splitSecond (κ c r E G P T : ℝ) (z y : ℂ) :
    let v := Complex.I*κ * (((c-1+r^2 : ℝ) : ℂ) * (E : ℂ) +
        2 * (G : ℂ) * (P : ℂ) + (r:ℂ)^2 * (z - conj z)) - (T : ℂ) - y
    v.re = -2*κ*r^2*z.im - T - y.re ∧
    v.im = κ*((c-1+r^2)*E + 2*G*P) - y.im := by
  simp only [sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> ring

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

private lemma secondBounds (hn : 1 ≤ n) (hk : 0 < κ) (hm : SixMode n l κ c Y Ω W)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    let E := wEnergy n l W r
    let M := Real.sqrt (radMass Y r * weighted n l Ω r)
    ∃ v, EulerAt (secondFlux n l κ c Y Ω W) v r ∧
      (n:ℝ) * weighted n l Ω r ≤ κ * E + M + (-(n:ℝ))*v.re ∧
      (n:ℝ)*κ*(c-1)*E ≤ M + (n:ℝ)*v.im ∧
      (n:ℝ)*κ*(-c-2/(n:ℝ)^2)*E ≤ M + (-(n:ℝ))*v.im := by
  refine ⟨_, secondFlux_deriv hn hm hr, ?_⟩
  have e := splitSecond κ c r (wEnergy n l W r) (gammaR n l r) (weighted n l W r)
    (weighted n l Ω r) (shearP n l W r) (waveProd n l Y Ω r)
  rw [e.1, e.2]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hnκ := mul_pos hn' hk
  have hmix := mixed_le hn l Y Ω r
  have hre := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (waveProd n l Y Ω r)) hn'.le
  have him := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (waveProd n l Y Ω r)) hn'.le
  rw [← abs_of_pos hn', ← abs_mul] at hre him
  rw [abs_of_pos hn'] at hre him
  have hy := abs_le.mp (him.trans hmix)
  constructor
  · have h := shear_abs hn l W hr
    have h' := mul_le_mul_of_nonneg_left (neg_le_abs (shearP n l W r).im)
      (by positivity : 0 ≤ 2*(n:ℝ)*r^2)
    linarith only [mul_le_mul_of_nonneg_left (h'.trans h) hk.le, (abs_le.mp (hre.trans hmix)).1]
  have he := wEnergy_nn hn l W r
  have hp := weighted_nn hn l W r
  obtain ⟨hg, hg'⟩ := gammaR_bounds hn l r
  constructor
  · have h0 := mul_nonneg hnκ.le (add_nonneg (mul_nonneg (sq_nonneg r) he)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg) hp))
    linarith only [h0, hy.2]
  have hw : gammaR n l r*weighted n l W r ≤ wEnergy n l W r/(n:ℝ)^2 := by
    apply (mul_le_of_le_one_left hp hg').trans
    rw [le_div_iff₀ (sq_pos_of_pos hn'), mul_comm]
    exact (weightMul hn l W r).trans (mass_le_energy hn l W hr)
  have hx := mul_nonneg hnκ.le
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le (n := 2))) he)
  have hq := mul_le_mul_of_nonneg_left hw hnκ.le
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hx, hq, hy.1]

theorem omegaPairing (hn : 1 ≤ n) (hk : 0 < κ) (hm : SixMode n l κ c Y Ω W)
    {t f : ℝ} (he : Moment (wEnergy n l W) 1) (ht : Moment (weighted n l Ω) t)
    (hf : Moment (radMass Y) f) :
    (n:ℝ)*t ≤ κ + Real.sqrt f * Real.sqrt t ∧
    -2/(n:ℝ)^2 - Real.sqrt f * Real.sqrt t / (n*κ) ≤ c ∧
    c ≤ 1 + Real.sqrt f * Real.sqrt t / (n*κ) := by
  obtain ⟨hc, hv⟩ := secondFlux_ends hn hm
  obtain ⟨b, hb, hb'⟩ := hf.cross ht (fun r _ => radMass_nn _ _) (fun r _ => weighted_nn hn _ _ _)
  have h := fun r hr => secondBounds hn hk hm (r := r) hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hnk := mul_pos hn' hk
  constructor
  · have hb1 : (n:ℝ)*t ≤ κ*1+b := by
      refine (ht.mul _).le_flux ((he.mul _).add hb) hc hv Complex.reCLM (-(n:ℝ)) ?_
      intro r hr
      obtain ⟨z, hz, ha, _⟩ := h r hr
      exact ⟨z, hz, ha⟩
    rw [mul_one] at hb1
    exact hb1.trans (add_le_add le_rfl hb')
  constructor
  · have hb2 : (n:ℝ)*κ*(-c-2/(n:ℝ)^2)*1 ≤ b := by
      refine (he.mul _).le_flux hb hc hv Complex.imCLM (-(n:ℝ)) ?_
      intro r hr
      obtain ⟨z, hz, _, _, ha⟩ := h r hr
      exact ⟨z, hz, ha⟩
    rw [mul_one, mul_comm] at hb2
    have h' := (le_div_iff₀ hnk).mpr (hb2.trans hb')
    rw [neg_div]
    linarith only [h']
  · have hb2 : (n:ℝ)*κ*(c-1)*1 ≤ b := by
      refine (he.mul _).le_flux hb hc hv Complex.imCLM n ?_
      intro r hr
      obtain ⟨z, hz, _, ha, _⟩ := h r hr
      exact ⟨z, hz, ha⟩
    rw [mul_one, mul_comm] at hb2
    have h' := (le_div_iff₀ hnk).mpr (hb2.trans hb')
    linarith only [h']

#print axioms omegaPairing
end Pipeflow
