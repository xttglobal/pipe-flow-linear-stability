/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EulerAt
import Pipeflow.PairDensities

/-! # Pair the third row with W in r dr / N -/
noncomputable section
namespace Pipeflow
open Set
open scoped ComplexConjugate

def waveRatio (n : ℕ) (l : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  euler f r / (radialN n l r : ℂ)

def waveProd (n : ℕ) (l : ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r:ℂ)^2 / (radialN n l r : ℂ) * (f r * conj (g r))

lemma cast_radialN (n : ℕ) (l r : ℝ) : (radialN n l r : ℂ) = waveN n l ((r:ℂ)^2) := by
  simp only [radialN, waveN, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow]

variable {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}

lemma radialN_cont (n : ℕ) (l : ℝ) : Continuous (radialN n l) :=
  continuous_const.add (continuous_const.mul (continuous_id.pow 2))

lemma ratio_cont (hn : 1 ≤ n) {f : ℝ → ℂ} (hf : RegularOrder n f) (l : ℝ) :
    Continuous (waveRatio n l f) :=
  hf.euler.1.continuous.div (Complex.continuous_ofReal.comp (radialN_cont n l))
    fun r => Complex.ofReal_ne_zero.mpr (radialN_pos hn l r).ne'

lemma waveProd_norm (hn : 1 ≤ n) (l : ℝ) (f g : ℝ → ℂ) (r : ℝ) :
    ‖waveProd n l f g r‖ = Real.sqrt (weighted n l f r * weighted n l g r) := by
  have h : ‖waveProd n l f g r‖^2 = weighted n l f r * weighted n l g r := by
    rw [waveProd, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_of_nonneg (radialN_pos hn l r).le, norm_mul, Complex.norm_conj, sq_abs]
    unfold weighted radMass
    ring
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h)

lemma thirdRatio (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (waveRatio n l W) (W r + (r:ℂ)^2 / (radialN n l r : ℂ)*Ω r) r := by
  have h := (hm.2.2.2.2.2.2.1 r hr).2.2
  have hnz := waveN_ne hn l r
  unfold waveRatio
  simp only [cast_radialN]
  refine EulerAt.ratio (l := l) hn (EulerAt.smooth hm.2.2.1.euler.1 r) ?_
  rw [h, mul_add (waveN _ _ _) (W r), ← mul_assoc (waveN _ _ _) (_ / _) _,
    mul_div_cancel₀ _ hnz, add_right_comm]

lemma thirdFlux (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    EulerAt (fun t => waveRatio n l W t * conj (W t))
      ((wEnergy n l W r : ℂ) + waveProd n l Ω W r) r := by
  refine ((thirdRatio hn hm hr).mul (EulerAt.smooth hm.2.2.1.1 r).bar).congr ?_
  rw [waveRatio, wEnergy, waveProd, Complex.ofReal_add, Complex.ofReal_div,
    Complex.sq_norm, Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

theorem thirdPairing (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W) {e t p : ℝ}
    (he : Moment (wEnergy n l W) e) (ht : Moment (weighted n l Ω) t)
    (hp : Moment (weighted n l W) p) :
    e ≤ Real.sqrt t * Real.sqrt p := by
  have hw := hm.2.2.1
  obtain ⟨b, hb, hb'⟩ := ht.cross hp (fun r _ => weighted_nn hn _ _ r)
    (fun r _ => weighted_nn hn _ _ r)
  have hc := (ratio_cont hn hw l).mul hw.1.continuous.star
  refine le_trans (he.le_by_flux hb
    (F := fun r => (waveRatio n l W r * conj (W r)).re)
    (Complex.continuous_re.comp hc).continuousOn ?_ ?_) hb'
  · simp only [hw.zero hn, hm.2.2.2.2.1, map_zero, mul_zero]
  intro r hr
  obtain ⟨d, hd, h⟩ := (thirdFlux hn hm hr).real
  refine ⟨d, hd, ?_⟩
  rw [h, Complex.add_re, Complex.ofReal_re, ← waveProd_norm hn]
  have ht' := (abs_le.mp (Complex.abs_re_le_norm (waveProd n l Ω W r))).1
  linarith only [ht']

#print axioms thirdPairing
end Pipeflow
