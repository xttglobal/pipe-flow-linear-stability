/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Pipeflow

open scoped ComplexConjugate

/-- Derivatives of the squared modulus and both components of the current
`p * conj Ω` in the zero mode, where `p = x Ω'`. -/
theorem zeroCurrent {Ω p : ℝ → ℂ} {x L κ c : ℝ}
    (hx : 0 < x) (hΩ : HasDerivAt Ω (p x / x) x)
    (hp : HasDerivAt p (((1/(x : ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) * Ω x) / 4) x) :
    HasDerivAt (fun t => ‖Ω t‖ ^ 2) (2 * (p x * conj (Ω x)).re / x) x ∧
    HasDerivAt (fun t => 2 * (p t * conj (Ω t)).re)
      (2 * ‖p x‖ ^ 2 / x + (1/x+L) * ‖Ω x‖ ^ 2 / 2) x ∧
    HasDerivAt (fun t => (p t * conj (Ω t)).im)
      (κ * (1-x-c) * ‖Ω x‖ ^ 2 / 4) x := by
  constructor
  · refine hΩ.norm_sq.congr_deriv ?_
    rw [Complex.inner, div_mul_eq_mul_div, Complex.div_ofReal_re]
    field_simp
  have hc : HasDerivAt (fun t => conj (Ω t)) (conj (p x / x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hΩ
  have hJ : HasDerivAt (fun t => p t * conj (Ω t))
      ((1/(x : ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) * (Complex.normSq (Ω x) : ℂ) / 4 +
        (Complex.normSq (p x) : ℂ) / x) x := by
    refine (hp.mul hc).congr_deriv ?_
    rw [div_mul_eq_mul_div, mul_assoc, Complex.mul_conj, map_div₀,
      Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj]
  constructor
  · refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hJ).const_mul 2).congr_deriv ?_
    simp [Complex.sq_norm, Complex.mul_re, Complex.mul_im, -one_div]
    ring
  · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hJ).congr_deriv ?_
    simp [Complex.sq_norm, Complex.mul_re, Complex.mul_im, -one_div]

#print axioms zeroCurrent

end Pipeflow
