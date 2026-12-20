/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroBilinear
import Pipeflow.EndUniqueness

namespace Pipeflow
open Set ComplexConjugate

/-- The initial flux signs put the normalized coefficients in the half-plane
and real ray required by the three product tests. -/
theorem terminalBound {y b w σ lam M : ℝ} {f p g q A B C D : ℝ → ℂ}
    (hf : EndSystem y b w σ lam f p) (hg : EndSystem y b w σ 0 g q)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hp : 0 ≤ (p 0 * conj (f 0)).re) (hq : 0 ≤ (q 0 * conj (g 0)).re)
    (hqr : (q 0 * conj (g 0)).im = 0)
    (hA : EndColumn y b w σ lam 1 0 A) (hB : EndColumn y b w σ lam 0 1 B)
    (hC : EndColumn y b w σ 0 1 0 C) (hD : EndColumn y b w σ 0 0 1 D)
    (hM : 0 ≤ M) (ht : ProductSigns M A B C D) :
    M * ‖f 0‖ * ‖g 0‖ < ‖endProduct f g‖ := by
  have nonneg {u v : ℂ} (h : 0 ≤ (u * conj v).re) : 0 ≤ (u / v).re := by
    rw [Complex.div_re, ← add_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] using h
  have realRatio : ((q 0 / g 0).re : ℂ) = q 0 / g 0 := by
    refine Complex.ext ?_ ?_
    · rfl
    rw [Complex.ofReal_im, Complex.div_im, ← sub_div]
    rw [Complex.mul_im, Complex.conj_im, Complex.conj_re, mul_neg, add_comm,
      ← sub_eq_add_neg] at hqr
    rw [hqr, zero_div]
  refine endDominates hA.choose_spec.1.1 hB.choose_spec.1.1 hC.choose_spec.1.1
    hD.choose_spec.1.1 ?_ ?_ hf0 hg0 (nonneg hp) (nonneg hq) hM ht
  · intro t ht'
    rw [endSuperposition hA hB hf t ht', mul_add, ← mul_assoc, mul_div_cancel₀ _ hf0]
  · intro t ht'
    rw [endSuperposition hC hD hg t ht', realRatio, mul_add, ← mul_assoc, mul_div_cancel₀ _ hg0]

#print axioms terminalBound

end Pipeflow
