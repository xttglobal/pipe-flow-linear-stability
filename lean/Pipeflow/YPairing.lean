/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ForceBound

/-! # Real and imaginary parts of the Y pairing -/
noncomputable section
namespace Pipeflow
open Set

variable {n : ℕ} {l κ c r : ℝ} {Y Ω W : ℝ → ℂ}

private lemma firstBounds (hn : 1 ≤ n) (hl : 0 < l) (hk : 0 < κ)
    (hm : SixMode n l κ c Y Ω W) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ v, EulerAt (firstFlux n l Y) v r ∧
      yEnergy n l Y r ≤ forceBound n l κ Y Ω W r + 1*v.re ∧
      (0 < speedDistance c → κ*speedDistance c*radMass Y r ≤
        forceBound n l κ Y Ω W r + driftBound n l Y r + (if c < 0 then 1 else -1)*v.im) := by
  refine ⟨_, firstFlux_deriv hn hm hr, ?_⟩
  have h := force_le hn hk l Y Ω W hr
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero,
    zero_sub, neg_zero, zero_add, add_zero]
  constructor
  · have hp := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*l^2)
      (gammaR_bounds hn l r).1) (weighted_nn hn l Y r)
    linarith only [hp, h₁.1]
  intro hd
  obtain ⟨h₃, h₄⟩ := abs_le.mp (drift_le hn hl Y hr)
  have h0 := mul_nonneg hk.le (radMass_nn Y r)
  unfold speedDistance at hd ⊢
  split
  · next hneg =>
    rw [max_eq_left (by linarith only [hneg] : c-1 ≤ -c),
      max_eq_right (by linarith only [hneg] : 0 ≤ -c)]
    linarith only [h₂.1, h₄, mul_nonneg (sub_nonneg.mpr
      (pow_le_one₀ hr.1.le hr.2.le (n := 2))) h0]
  · next hnneg =>
    have hc : 1 < c := by
      by_contra! he
      exact hd.not_ge (max_le le_rfl (max_le (neg_nonpos.mpr (le_of_not_gt hnneg))
        (sub_nonpos.mpr he)))
    rw [max_eq_right (by linarith only [hc] : -c ≤ c-1),
      max_eq_right (by linarith only [hc] : 0 ≤ c-1)]
    linarith only [h₂.2, h₃, mul_nonneg (sq_nonneg r) h0]

private lemma forceMoment (hn : 1 ≤ n) (hk : 0 < κ)
    {t f : ℝ} (he : Moment (wEnergy n l W) 1) (ht : Moment (weighted n l Ω) t)
    (hf : Moment (radMass Y) f) :
    ∃ b, Moment (forceBound n l κ Y Ω W) b ∧
      b ≤ (4*κ + 4*l^2*Real.sqrt t/n)*Real.sqrt f := by
  obtain ⟨s, hs, hs'⟩ := he.cross hf (fun r _ => wEnergy_nn hn _ _ _) (fun r _ => radMass_nn _ _)
  obtain ⟨v, hv, hv'⟩ := hf.cross ht (fun r _ => radMass_nn _ _) (fun r _ => weighted_nn hn _ _ _)
  refine ⟨_, (hs.mul (4*κ)).add (hv.mul (4*l^2/n)), ?_⟩
  rw [Real.sqrt_one, one_mul] at hs'
  refine (add_le_add (mul_le_mul_of_nonneg_left hs' (by positivity))
    (mul_le_mul_of_nonneg_left hv' (by positivity))).trans_eq ?_
  ring

theorem yPairing (hn : 1 ≤ n) (hl : 0 < l) (hk : 0 < κ) (hm : SixMode n l κ c Y Ω W)
    {t f h : ℝ} (he : Moment (wEnergy n l W) 1) (ht : Moment (weighted n l Ω) t)
    (hf : Moment (radMass Y) f) (hh : Moment (yEnergy n l Y) h) :
    let A := 4*κ + 4*l^2*Real.sqrt t/n
    h ≤ A * Real.sqrt f ∧
      (0 < speedDistance c → κ*speedDistance c*f ≤
        A * Real.sqrt f + (l/n) * (Real.sqrt h * Real.sqrt f)) := by
  obtain ⟨hc, hv⟩ := firstFlux_ends hn hm.1 hm.2.2.2.1 l
  obtain ⟨b, hb, hb'⟩ := forceMoment hn hk he ht hf
  constructor
  · refine le_trans (hh.le_flux hb hc hv Complex.reCLM 1 ?_) hb'
    intro r hr
    obtain ⟨z, hz, h', _⟩ := firstBounds hn hl hk hm hr
    exact ⟨z, hz, h'⟩
  intro hd
  obtain ⟨d, hd', hd''⟩ := hh.cross hf (fun r _ => yEnergy_nn hn _ _ _) (fun r _ => radMass_nn _ _)
  refine le_trans ((hf.mul (κ*speedDistance c)).le_flux (hb.add (hd'.mul (l/n))) hc hv
    Complex.imCLM (if c < 0 then 1 else -1) ?_) (add_le_add hb'
    (mul_le_mul_of_nonneg_left hd'' (by positivity)))
  intro r hr
  obtain ⟨z, hz, _, h'⟩ := firstBounds hn hl hk hm hr
  exact ⟨z, hz, h' hd⟩

#print axioms yPairing
end Pipeflow
