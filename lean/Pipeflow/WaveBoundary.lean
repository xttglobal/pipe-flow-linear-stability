/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! # Regularity and boundary data for the three coupled fields -/
noncomputable section
namespace Pipeflow
open Set Filter
open scoped ContDiff Topology

def SixMode (n : ℕ) (l κ c : ℝ) (Y Ω W : ℝ → ℂ) : Prop :=
  RegularOrder n Y ∧ RegularOrder n Ω ∧ RegularOrder n W ∧
  Y 1 = 0 ∧ W 1 = 0 ∧ euler W 1 = 0 ∧ SixSystem n l κ c Y Ω W ∧
  ∃ r ∈ Ioo (0:ℝ) 1, Y r ≠ 0 ∨ W r ≠ 0

lemma waveN_pos {n : ℕ} (hn : 1 ≤ n) (l r : ℝ) : 0 < (n:ℝ)^2 + l^2*r^2 := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  positivity

lemma waveN_ne {n : ℕ} (hn : 1 ≤ n) (l r : ℝ) : waveN n l ((r:ℂ)^2) ≠ 0 := by
  simpa only [waveN, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr (waveN_pos hn l r).ne'

lemma waveA_smooth {n : ℕ} (hn : 1 ≤ n) (l : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ => waveA n l ((r:ℂ)^2)) := by
  have h : ContDiff ℝ ∞ (fun r : ℝ => waveN n l ((r:ℂ)^2)) :=
    contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))
  simp only [waveA, div_eq_mul_inv]
  exact contDiff_const.mul (h.inv (waveN_ne hn l))

lemma waveV_smooth (κ c : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ => waveV κ c ((r:ℂ)^2)) :=
  contDiff_const.mul ((contDiff_const.sub (Complex.ofRealCLM.contDiff.pow 2)).sub contDiff_const)

variable {n : ℕ} {f g : ℝ → ℂ}

lemma RegularOrder.add (hf : RegularOrder n f) (hg : RegularOrder n g) :
    RegularOrder n (fun r => f r + g r) := by
  obtain ⟨hf, u, hu, ef⟩ := hf
  obtain ⟨hg, v, hv, eg⟩ := hg
  refine ⟨hf.add hg, _, hu.add hv, fun r hr => ?_⟩
  dsimp only
  rw [ef r hr, eg r hr, mul_add]

lemma RegularOrder.sub (hf : RegularOrder n f) (hg : RegularOrder n g) :
    RegularOrder n (fun r => f r - g r) := by
  obtain ⟨hf, u, hu, ef⟩ := hf
  obtain ⟨hg, v, hv, eg⟩ := hg
  refine ⟨hf.sub hg, _, hu.sub hv, fun r hr => ?_⟩
  dsimp only
  rw [ef r hr, eg r hr, mul_sub]

lemma RegularOrder.mul_left (hf : RegularOrder n f) (hg : ContDiff ℝ ∞ g) :
    RegularOrder n (fun r => g r * f r) := by
  obtain ⟨hf, u, hu, ef⟩ := hf
  refine ⟨hg.mul hf, _, hg.mul hu, fun r hr => ?_⟩
  dsimp only
  rw [ef r hr, mul_left_comm]

lemma RegularOrder.zero (hf : RegularOrder n f) (hn : 1 ≤ n) : f 0 = 0 := by
  obtain ⟨_, g, _, he⟩ := hf
  rw [he 0 ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero, zero_pow (Nat.ne_of_gt hn), zero_mul]

theorem waveWall {l κ c : ℝ} {W A H Q : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ W) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (hs : WaveSystem n l κ c W A H Q) (ha₁ : A 1 = 0) (hh₁ : H 1 = 0) :
    waveY n l W H 1 = 0 ∧ euler W 1 = 0 := by
  have he : EqOn (euler W) (fun r : ℝ => -A r - (r:ℂ)^2 * H r) (Ioo 0 1) :=
    fun r hr => (hs r hr).1
  have he₁ := he.closure (euler_smooth hw).continuous
    (ha.continuous.neg.sub ((Complex.continuous_ofReal.pow 2).mul hh.continuous))
    (show (1 : ℝ) ∈ closure (Ioo 0 1) by
      rw [closure_Ioo zero_ne_one]
      exact right_mem_Icc.mpr zero_le_one)
  have hd : euler W 1 = 0 := by simpa [ha₁, hh₁] using he₁
  exact ⟨by simp [waveY, hd, hh₁], hd⟩

theorem waveNontrivial {l κ c : ℝ} {u v w Q : ℝ → ℂ} (hn : 1 ≤ n) (hl : 0 < l)
    (hs : WaveSystem n l κ c (radW u) (radA n v) (radH l w) Q)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0) :
    ∃ r ∈ Ioo (0:ℝ) 1, waveY n l (radW u) (radH l w) r ≠ 0 ∨ radW u r ≠ 0 := by
  by_contra h
  obtain ⟨r, hr, hne⟩ := hne
  have hw : ∀ t ∈ Ioo (0:ℝ) 1, radW u t = 0 :=
    fun t ht => by_contra fun hwt => h ⟨t, ht, .inr hwt⟩
  have he : radW u =ᶠ[𝓝 r] (fun _ => 0) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) hw
  have hd : euler (radW u) r = 0 := by
    rw [euler, he.deriv_eq, deriv_const, mul_zero]
  have hy : waveY n l (radW u) (radH l w) r = 0 :=
    by_contra fun hyt => h ⟨r, hr, .inl hyt⟩
  have hh : radH l w r = 0 := by simpa [waveY, hd] using hy
  have ha : radA n v r = 0 := by simpa [hd, hh] using (hs r hr).1.symm
  have hr' := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hu := (mul_eq_zero.mp (show (r:ℂ) * u r = 0 from hw r hr)).resolve_left hr'
  have hv := (mul_eq_zero.mp (show Complex.I*n*r*v r = 0 from ha)).resolve_left
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hn') hr')
  have hw' := (mul_eq_zero.mp (show Complex.I*l*w r = 0 from hh)).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'))
  simp [hu, hv, hw'] at hne

end Pipeflow
