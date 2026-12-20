/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Norm

namespace Pipeflow

open scoped ComplexConjugate

/-- The three coefficient tests bound the last integral. -/
theorem zeroLastTest {a f g h p : ℂ} {d M : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hp : 0 ≤ p.re)
    (h₀ : M * ‖g‖ < (a * conj g).re)
    (h₁ : M * ‖h‖ < (a * conj h + f * conj g).re)
    (h₂ : 0 < (f * conj h).re) :
    M < ‖a + f * d + p * (g + h * d)‖ := by
  let z := g + h * d
  have expand : (a + f * d) * conj z =
      a * conj g + (a * conj h + f * conj g) * d + f * conj h * d * d := by
    unfold z
    rw [map_add, map_mul, Complex.conj_ofReal]
    ring
  have hpz : 0 ≤ (p * z * conj z).re := by
    rw [mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal]
    exact mul_nonneg hp (Complex.normSq_nonneg z)
  refine lt_of_mul_lt_mul_right ?_ (norm_nonneg z)
  calc
    M * ‖z‖ ≤ M * (‖g‖ + ‖h * d‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le g (h * d)) hM
    _ = M * ‖g‖ + M * ‖h‖ * d := by
      rw [Complex.norm_mul, Complex.norm_of_nonneg hd, mul_add, mul_assoc]
    _ < (a * conj g).re + (a * conj h + f * conj g).re * d :=
      add_lt_add_of_lt_of_le h₀ (mul_le_mul_of_nonneg_right h₁.le hd)
    _ ≤ (a * conj g).re + (a * conj h + f * conj g).re * d + (f * conj h).re * d * d :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg h₂.le hd) hd)
    _ = ((a + f * d) * conj z).re := by
      simp only [expand, Complex.add_re, Complex.re_mul_ofReal]
    _ ≤ ((a + f * d + p * z) * conj z).re := by
      rw [add_mul (a + f * d) (p * z), Complex.add_re]
      exact le_add_of_nonneg_right hpz
    _ ≤ ‖(a + f * d + p * z) * conj z‖ := Complex.re_le_norm _
    _ = ‖a + f * d + p * z‖ * ‖z‖ := by rw [Complex.norm_mul, Complex.norm_conj]

end Pipeflow
