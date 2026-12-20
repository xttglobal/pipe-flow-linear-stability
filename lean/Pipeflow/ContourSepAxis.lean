/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourSepJoin

/-! # The initial value of the form at the axis -/
noncomputable section
namespace Pipeflow.Contour
open Set

private theorem evaluate_cont {κ : ℝ} {f D p e : ℝ → ℝ} {o ρ R C μ : ℝ → ℂ}
    {u : ℝ → SixState}
    (hf : ContinuousAt f 0) (hD : ContinuousAt D 0)
    (hp : ContinuousAt p 0) (ho : ContinuousAt o 0) (he : ContinuousAt e 0)
    (hρ : ContinuousAt ρ 0) (hR : ContinuousAt R 0)
    (hC : ContinuousAt C 0) (hμ : ContinuousAt μ 0)
    (hu : ContinuousWithinAt u (Ioi 0) 0) :
    ContinuousWithinAt (fun t => evaluate κ (f t) (D t) (p t) (o t) (e t)
      (ρ t) (R t) (C t) (μ t) (u t)) (Ioi 0) 0 := by
  have h := continuousWithinAt_pi.mp hu
  have hr := hR.continuousWithinAt (s := Ioi 0)
  have hv := hρ.continuousWithinAt (s := Ioi 0)
  have hs := hr.neg.mul ((continuousWithinAt_const (b := (2:ℂ))).sub hv)
  have hc := hC.continuousWithinAt (s := Ioi 0)
  have hm := hμ.continuousWithinAt (s := Ioi 0)
  have hA := (h 0).sub (hr.mul (h 2))
  have hB := (h 1).sub (hs.mul (h 2))
  have hA₁ := (h 3).sub (hr.mul (h 5))
  have hB₁ := (h 4).sub (hs.mul (h 5))
  have hz := ((h 2).sub (hc.mul (hB.add (hv.mul hA)))).mul
    (continuousWithinAt_const (b := (Real.sqrt κ:ℂ)))
  have hw := ((h 5).sub (hc.mul (hB₁.add (hv.mul hA₁)))).mul
    (continuousWithinAt_const (b := (Real.sqrt κ:ℂ)))
  have h₀ := hA.add (hA₁.mul hm)
  have h₂ := hA.sub (hA₁.mul hm)
  have h₁ := (hB.add (hB₁.mul hm)).sub ((hv.mul h₂).div_const 4)
  have h₃ := (hB.sub (hB₁.mul hm)).sub ((hv.mul h₀).div_const 4)
  have hcross := Complex.continuous_re.continuousAt.comp_continuousWithinAt
    (((Complex.continuous_conj.continuousAt.comp_continuousWithinAt hz).mul
      ho.continuousWithinAt).mul hw)
  exact (hD.continuousWithinAt.mul
    (((continuousWithinAt_const.mul (h₀.norm.pow 2)).add (h₁.norm.pow 2)).sub
      ((continuousWithinAt_const.add (continuousWithinAt_const.mul hf.continuousWithinAt)).mul
        ((continuousWithinAt_const.mul (h₂.norm.pow 2)).add (h₃.norm.pow 2))))).add
    (((hp.continuousWithinAt.mul (hz.norm.pow 2)).add (continuousWithinAt_const.mul hcross)).add
      (he.continuousWithinAt.mul (hw.norm.pow 2)))

private theorem sqrt_inv_cont {N : ℝ → ℂ} (hN : ContinuousAt N 0) (h : 0 < (N 0).re) :
    ContinuousAt (fun t => (Complex.sqrt (N t))⁻¹) 0 := by
  have hn : N 0 ≠ 0 := by intro he; simp [he] at h
  have hs := (Complex.continuousAt_sqrt (Or.inl h.le)).comp hN
  exact hs.inv₀ (by rw [Function.comp_apply, sqrt_eq_exp hn]; exact Complex.exp_ne_zero _)

/-- All denominators have nonzero limits at zero. The only one-sided
continuity used for the state is its limit from the open right half-plane. -/
theorem axis_continuous {n : ℕ} {l κ c : ℝ} {q : ℂ → SixState}
    (hn : 1 ≤ n) (hq : ContinuousWithinAt q {x | 0 < x.re} 0) :
    ContinuousWithinAt (first n l κ c q) (Ici 0) 0 := by
  let x := path n l
  let N := fun t => waveN n l (x t)
  let m := fun t => x t * waveV κ c (x t)
  let M := fun t => N t + m t
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx : ContinuousAt x 0 := (path_continuous n l).continuousAt
  have hN : ContinuousAt N 0 := by unfold N waveN; fun_prop
  have hm : ContinuousAt m 0 := by unfold m waveV; fun_prop
  have hM : ContinuousAt M 0 := hN.add hm
  have hn₀ : 0 < (N 0).re := by
    simp [N, waveN, x, pow_two]
    positivity
  have hm₀ : 0 < (M 0).re := by simpa [M, m, x] using hn₀
  have hN₀ : N 0 ≠ 0 := by intro he; simp [he] at hn₀
  have hM₀ : M 0 ≠ 0 := by intro he; simp [he] at hm₀
  have hsq : ContinuousAt (mSq n l) 0 := by unfold mSq; fun_prop
  have hsq₀ : 0 < mSq n l 0 := by simp [mSq]; positivity
  have hf : ContinuousAt (weight n l) 0 := by unfold weight; fun_prop
  have hd : ContinuousAt (fun t => 100/(64*mSq n l t)) 0 :=
    continuousAt_const.div (continuousAt_const.mul hsq) (mul_ne_zero (by norm_num) hsq₀.ne')
  have ho : ContinuousAt (fun t => off n l t (tau n l)) 0 := by
    have ha : ContinuousAt (fun t => Complex.I * (tau n l * (1-weight n l t) : ℝ)) 0 :=
      by fun_prop
    have hb := (Complex.continuous_ofReal.continuousAt.comp hsq.sqrt).mul hN
    exact continuousAt_const.mul ((sqrt_inv_cont hN hn₀).add (ha.div hb
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq₀).ne') hN₀)))
  have he : ContinuousAt (diag n l) 0 :=
    (continuousAt_const.mul hf).div hN.norm (norm_ne_zero_iff.mpr hN₀)
  have hb : ContinuousAt (fun t => 4*Complex.I*κ*x t*((n:ℂ)^2/N t)) 0 :=
    (continuousAt_const.mul hx).mul (continuousAt_const.div hN hN₀)
  have hu : ContinuousWithinAt (fun t => q (x t)) (Ioi 0) 0 := by
    exact hq.comp_of_eq hx.continuousWithinAt
      (fun t ht => show 0 < (x t).re by simpa [x] using ht) (path_zero n l)
  exact continuousWithinAt_Ioi_iff_Ici.mp
    (evaluate_cont (κ := κ) hf hd (continuousAt_const.mul hf) ho he
      (hm.div hM hM₀) (hb.div hM hM₀) (hx.div hM hM₀) (sqrt_inv_cont hM hm₀) hu)

theorem axis_zero {n : ℕ} {l κ c : ℝ} {q : ℂ → SixState} (hq : q 0 = 0) :
    first n l κ c q 0 = 0 := by
  simp [first, form, path_zero, hq, evaluate]

end Pipeflow.Contour
