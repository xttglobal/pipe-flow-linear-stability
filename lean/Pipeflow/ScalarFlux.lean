/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set
open scoped ContDiff ComplexConjugate

/-- Completing the square in the flux derivative gives the disc barrier bound. -/
theorem scalarFlux {B : ℝ → ℝ} {f : ℝ → ℂ} (hb : DiscBarrier B) (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ e : ℝ, (578/100)*r*Complex.normSq (f r) ≤ e ∧
      HasDerivAt (energyFlux B f)
        (((r:ℂ) * deriv (deriv f) r + deriv f r) * conj (f r) + e) r := by
  obtain ⟨hdB, hB⟩ := hb.2.2 r hr
  refine ⟨Complex.normSq ((r : ℂ) * deriv f r - B r * f r) / r -
    (deriv B r + B r ^ 2 / r) * Complex.normSq (f r), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hB (Complex.normSq_nonneg (f r))
    rw [neg_mul, neg_mul] at h
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_of_le (div_nonneg (Complex.normSq_nonneg _) hr.1.le)
      (le_neg_of_le_neg h)
  · obtain ⟨df, hf'⟩ := contDiff_infty_iff_deriv.mp hf
    have ddf := ((contDiff_infty_iff_deriv.mp hf').1 r).hasDerivAt
    have hc : HasDerivAt (fun t => conj (f t)) (conj (deriv f r)) r :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (df r).hasDerivAt
    have h₁ := (hasDerivAt_id' r).ofReal_comp.mul ddf
    have h₂ := hdB.hasDerivAt.ofReal_comp.mul (df r).hasDerivAt
    refine ((h₁.sub h₂).mul hc).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      ← Complex.mul_conj, map_sub, map_mul, Complex.conj_ofReal]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    field_simp
    ring

#print axioms scalarFlux

end Pipeflow
