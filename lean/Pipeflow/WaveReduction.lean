/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RadialEnergy
import Pipeflow.WaveBoundary
import Pipeflow.WaveExtract
import Pipeflow.WaveOrder
import Pipeflow.WavePressure
import Pipeflow.WaveU
import Pipeflow.WaveY
import Pipeflow.SixAlgebra
import Pipeflow.SmoothModes

/-! # From a neutral velocity eigenfield to the three coupled equations -/
noncomputable section
namespace Pipeflow
open Set
open scoped ContDiff

private lemma euler_diff {U Y : ℝ → ℂ} (hu : ContDiff ℝ ∞ U) (hy : ContDiff ℝ ∞ Y) :
    euler (fun r => U r - Y r) = fun r => euler U r - euler Y r := by
  funext r
  have h := ((contDiff_infty_iff_deriv.mp hu).1 r).hasDerivAt.fun_sub
    ((contDiff_infty_iff_deriv.mp hy).1 r).hasDerivAt
  rw [euler, h.deriv, mul_sub]
  rfl

theorem waveReduction {n : ℕ} {l κ c : ℝ} {W A H Q : ℝ → ℂ}
    (hn : 1 ≤ n) (hw : RegularOrder n W) (ha : ContDiff ℝ ∞ A)
    (hh : RegularOrder n H) (hq : RegularOrder n Q)
    (hs : WaveSystem n l κ c W A H Q) :
    RegularOrder n (waveY n l W H) ∧
    RegularOrder n (fun r => waveU κ c W Q r - waveY n l W H r) ∧
    SixSystem n l κ c (waveY n l W H) (fun r => waveU κ c W Q r - waveY n l W H r) W := by
  let U := waveU κ c W Q
  let Y := waveY n l W H
  let Ω := fun r => U r - Y r
  have hy : RegularOrder n Y := (hh.mul_left (contDiff_const (c := (2:ℂ)))).add
    (hw.euler.mul_left (waveA_smooth hn l))
  have hu : RegularOrder n U := (hw.mul_left (waveV_smooth κ c)).add hq.euler
  have ho : RegularOrder n Ω := hu.sub hy
  have hW : ∀ r ∈ Ioo (0:ℝ) 1, let x := (r:ℂ)^2
      euler (euler W) r = waveN n l x*W r + x*waveA n l x*euler W r + x*Ω r := by
    intro r hr
    dsimp only [Ω, U, Y, waveU, waveY]
    rw [(hs r hr).2.1]
    ring
  have hd := wavePressure hw.1 ha hh.1 hq.1 hs
  have hU := waveULaws (c := c) hw.1 hq.1 hd
  have hY := waveYLaws hn hw.1 hh.1 ho.1 hW
  refine ⟨hy, ho, ?_⟩
  intro r hr
  have ho₁ : euler Ω = fun r => euler U r - euler Y r := euler_diff hu.1 hy.1
  have ho₂ : euler (euler Ω) = fun r => euler (euler U) r - euler (euler Y) r := by
    rw [ho₁, euler_diff (euler_smooth hu.1) (euler_smooth hy.1)]
  have he := (hY r hr).2
  rw [(hs r hr).2.2.2] at he
  exact sixAlgebra (H := H r) (Q := Q r) (Q₁ := euler Q r) (waveN_ne hn l r) rfl
    (sub_add_cancel (U r) (Y r))
    ((congrArg (fun f : ℝ → ℂ => f r + euler Y r) ho₁).trans
      ((sub_add_cancel _ _).trans (hU r hr).1))
    ((congrArg (fun f : ℝ → ℂ => f r + euler (euler Y) r) ho₂).trans
      ((sub_add_cancel _ _).trans (hU r hr).2)) he (hW r hr)

/-- Every neutral wave with positive frequencies supplies regular data and
no slip for the same six rows used on the two parameter ranges. -/
theorem reduceWave {n : ℕ} {R l c : ℝ} (hR : 0 < R) (hl : 0 < l) (hn : 1 ≤ n)
    (he : RadialEigen R l n (-Complex.I*l*c)) :
    ∃ Y Ω W, SixMode n l (l*R) c Y Ω W ∧ ∃ r ∈ Ioo (0:ℝ) 1, W r ≠ 0 := by
  obtain ⟨u, v, w, p, hu, hv, hw, hp, heq, hne⟩ := smoothModes he
  obtain ⟨r, hr, hur⟩ := radialMotion hR (by simp) heq hu hv hw hp hne
  have hs := waveExtract hR heq hu hv hw hp
  obtain ⟨hW, hH, hQ⟩ := waveOrder hn heq hu hw hp
  have hA : ContDiff ℝ ∞ (radA n v) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hv
  obtain ⟨hy, ho, hsys⟩ := waveReduction hn hW hA hH hQ hs
  obtain ⟨_, _, _, _, hu₁, hv₁, hw₁, _⟩ := heq
  obtain ⟨hy₁, hd₁⟩ := waveWall hW.1 hA hH.1 hs
    (by simp [radA, hv₁]) (by simp [radH, hw₁])
  exact ⟨_, _, _, ⟨hy, ho, hW, hy₁, by simp [radW, hu₁], hd₁, hsys,
    waveNontrivial hn hl hs hne⟩, r, hr, mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') hur⟩

#print axioms reduceWave
end Pipeflow
