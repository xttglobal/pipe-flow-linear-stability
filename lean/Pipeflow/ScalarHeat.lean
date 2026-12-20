/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Pipeflow

open Set
open scoped ContDiff ComplexConjugate Topology

private theorem heatCurrent_nonneg {r L : ℝ} {a b c : ℂ}
    (hr : 0 < r) (hL : 0 ≤ L) (h : 0 ≤ ((c + b / r - (L : ℂ) * a) * star a).re) :
    0 ≤ (b * conj a).re + r * ((c * conj a).re + Complex.normSq b) := by
  rw [Complex.star_def, sub_mul, add_mul, div_mul_eq_mul_div, mul_assoc (L : ℂ),
    Complex.mul_conj, Complex.sub_re, Complex.add_re, Complex.div_ofReal_re,
    Complex.re_ofReal_mul, Complex.ofReal_re] at h
  have hp := mul_nonneg hr.le ((mul_nonneg hL (Complex.normSq_nonneg a)).trans (sub_nonneg.mp h))
  rw [mul_add, mul_div_cancel₀ _ hr.ne', add_comm] at hp
  rw [mul_add, ← add_assoc]
  exact add_nonneg hp (mul_nonneg hr.le (Complex.normSq_nonneg b))

/-- The scalar radial heat inequality forces a regular solution vanishing at
the wall to vanish throughout the interior. -/
theorem scalarHeat {g : ℝ → ℂ} {k : ℕ} {L : ℝ} {v : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hv : ∀ r ∈ Icc (0 : ℝ) 1, v r = (r : ℂ) ^ k * g (r ^ 2)) (hw : v 1 = 0) (hL : 0 ≤ L)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ ((deriv (deriv v) r + deriv v r / r - (L : ℂ) * v r) *
      star (v r)).re) : ∀ r ∈ Ioo (0 : ℝ) 1, v r = 0 := by
  let f := fun r : ℝ => (r : ℂ) ^ k * g (r ^ 2)
  have hf : ContDiff ℝ ∞ f :=
    (Complex.ofRealCLM.contDiff.pow k).mul (hg.comp (contDiff_id.pow 2))
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hf
  have hdd := (contDiff_infty_iff_deriv.mp hd').1
  let J := fun r : ℝ => r * (deriv f r * conj (f r)).re
  have hJ (r : ℝ) : HasDerivAt J ((deriv f r * conj (f r)).re +
      r * ((deriv (deriv f) r * conj (f r)).re + Complex.normSq (deriv f r))) r := by
    have hc : HasDerivAt (fun t => conj (f t)) (conj (deriv f r)) r :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hd r).hasDerivAt
    have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((hdd r).hasDerivAt.mul hc)
    refine ((hasDerivAt_id' r).mul hp).congr_deriv ?_
    simp only [one_mul, Function.comp_apply, Pi.mul_apply, Complex.reCLM_apply,
      Complex.add_re, Complex.mul_conj, Complex.ofReal_re]
  have hJmono : MonotoneOn J (Icc 0 1) := by
    have hdiff : Differentiable ℝ J := fun r => (hJ r).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [interior_Icc]
    intro r hr
    have he : v =ᶠ[𝓝 r] f := Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) (fun x hx => hv x hx)
    have hh := h r hr
    rw [he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds] at hh
    rw [(hJ r).deriv]
    exact heatCurrent_nonneg hr.1 hL hh
  have hs : MonotoneOn (fun r => ‖f r‖ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hf.continuous.norm.pow 2).continuousOn
      (fun x _ => (hd x).hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro r hr
    have hp : 0 ≤ J r := by
      simpa only [J, zero_mul] using
        hJmono (left_mem_Icc.mpr zero_le_one) ⟨hr.1.le, hr.2.le⟩ hr.1.le
    rw [(hd r).hasDerivAt.norm_sq.deriv, Complex.inner]
    exact mul_nonneg zero_le_two (nonneg_of_mul_nonneg_right hp hr.1)
  intro r hr
  have hw' : f 1 = 0 := (hv 1 (right_mem_Icc.mpr zero_le_one)).symm.trans hw
  have hle : ‖f r‖ ^ 2 ≤ ‖f 1‖ ^ 2 :=
    hs ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr zero_le_one) hr.2.le
  rw [hw', norm_zero, zero_pow two_ne_zero] at hle
  exact (hv r ⟨hr.1.le, hr.2.le⟩).trans
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

#print axioms scalarHeat

end Pipeflow
