/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourSepForm

/-! # Path geometry and agreement of the two forms -/
noncomputable section
namespace Pipeflow.Contour

theorem join_bounds (n : ℕ) (l : ℝ) : 3/8 ≤ join n l ∧ join n l ≤ 1/2 := by
  unfold join
  split <;> norm_num

theorem join_pos (n : ℕ) (l : ℝ) : 0 < join n l :=
  lt_of_lt_of_le (by norm_num) (join_bounds n l).1

theorem path_first {n : ℕ} {l t : ℝ} (ht : t ≤ join n l) :
    path n l t = t * (1 + Complex.I * eta n l) := by
  have h : eta n l * t ≤ 9/25*(1-t) := by
    unfold eta
    unfold join at ht
    split <;> rename_i h <;> simp [h] at ht <;> linarith
  rw [path, min_eq_left h, Complex.ofReal_mul]
  ring

theorem path_second {n : ℕ} {l t : ℝ} (ht : join n l ≤ t) :
    path n l t = 1 - (1 - (t:ℂ)) * (1 - 9/25*Complex.I) := by
  have h : 9/25*(1-t) ≤ eta n l * t := by
    unfold eta
    unfold join at ht
    split <;> rename_i h <;> simp [h] at ht <;> linarith
  rw [path, min_eq_right h]
  push_cast
  ring

@[simp] theorem path_zero (n : ℕ) (l : ℝ) : path n l 0 = 0 := by
  rw [path_first (join_pos n l).le]
  simp

@[simp] theorem path_re (n : ℕ) (l t : ℝ) : (path n l t).re = t := by
  simp [path]

theorem path_continuous (n : ℕ) (l : ℝ) : Continuous (path n l) := by
  unfold path
  fun_prop

theorem path_im {n : ℕ} {l t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (path n l t).im := by
  simp only [path, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have he : 0 ≤ eta n l := by unfold eta; split <;> norm_num
  exact le_min (mul_nonneg he ht.1) (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))

/-- For x ≠ 0 the scalar product of x and M is positive. In particular the
principal square root in the fast coordinates misses the cut. -/
theorem slit {n : ℕ} {l κ c : ℝ} (hn : 1 ≤ n) (hκ : 0 ≤ κ)
    {x : ℂ} (hr : 0 < x.re) (hi : 0 ≤ x.im) :
    waveN n l x + x * waveV κ c x ∈ Complex.slitPlane := by
  let M := waveN n l x + x * waveV κ c x
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : M.re*x.re + M.im*x.im =
      (n:ℝ)^2*x.re + (l^2 + κ*x.im)*(x.re^2+x.im^2) := by
    simp [M, waveN, waveV, pow_two]
    ring
  have hp : 0 < M.re*x.re + M.im*x.im := he.symm ▸ (by positivity :
    0 < (n:ℝ)^2*x.re + (l^2 + κ*x.im)*(x.re^2+x.im^2))
  change 0 < M.re ∨ M.im ≠ 0
  by_cases h : M.im = 0
  · rw [h, zero_mul, add_zero] at hp
    exact Or.inl (pos_of_mul_pos_left hp hr.le)
  exact Or.inr h

@[simp] theorem correction_zero (j : ℕ) (c y : ℝ) : correction j c y 0 = 0 := by
  simp [correction, bern]

/-- At either join the fast denominator is 64 m₀² and the two normalized
Hermitian triples agree. No continuity assumption on the solution is needed. -/
theorem agreement (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) :
    second n l κ c q (join n l) = first n l κ c q (join n l) := by
  by_cases h : 3 ≤ kSq n l
  · have hc : (1:ℝ)/2 + |c| ≠ 0 := by positivity
    norm_num [first, second, join, h, tau, div_self hc]
    congr 1
    ring
  · have hc : (5:ℝ)/8 + |c| ≠ 0 := by positivity
    norm_num [first, second, join, h, tau, div_self hc]
    congr 1 <;> ring

end Pipeflow.Contour
