/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxisSystem
import Mathlib.Tactic.LinearCombination

namespace Pipeflow
open Set
open scoped ContDiff

private theorem derivOn_linear {u v w : ℝ → ℂ} {a b : ℂ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, u x = a * v x - b * w x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, deriv u x = a * deriv v x - b * deriv w x := by
  intro x hx
  refine HasDerivAt.deriv ?_
  apply (((hv x).hasDerivAt.const_mul a).sub
    ((hw x).hasDerivAt.const_mul b)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using he y hy

private theorem radialOpOn_linear {u v w : ℝ → ℂ} {a b : ℂ} {L x : ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (he : ∀ y ∈ Ioo (0 : ℝ) 1, u y = a * v y - b * w y) (hx : x ∈ Ioo (0 : ℝ) 1) :
    radialOp L u x = a * radialOp L v x - b * radialOp L w x := by
  obtain ⟨dv, hv'⟩ := contDiff_infty_iff_deriv.mp hv
  obtain ⟨dw, hw'⟩ := contDiff_infty_iff_deriv.mp hw
  have he' := derivOn_linear dv dw he
  have he'' := derivOn_linear (contDiff_infty_iff_deriv.mp hv').1
    (contDiff_infty_iff_deriv.mp hw').1 he'
  unfold radialOp
  rw [he'' x hx, he' x hx, he x hx]
  ring

/-- Eliminate the axial velocity and pressure in the open interval of squared radii. -/
theorem axisElim {R l c : ℝ} {f h P : ℝ → ℂ} (hs : AxisSystem R l c f h P) :
    ∀ x ∈ Ioo (0:ℝ) 1, radialOp (l^2) (radialOp (l^2) f) x =
      Complex.I * (l * R : ℝ) * (1 - x - c : ℝ) * radialOp (l^2) f x := by
  obtain ⟨hf, hh, hP, _, _, he⟩ := hs
  obtain ⟨df, hf'⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨dh, hh'⟩ := contDiff_infty_iff_deriv.mp hh
  obtain ⟨dh', hh''⟩ := contDiff_infty_iff_deriv.mp hh'
  have df' := (contDiff_infty_iff_deriv.mp hf').1
  have dh'' := (contDiff_infty_iff_deriv.mp hh'').1
  have dP := (contDiff_infty_iff_deriv.mp hP).1
  -- Differentiating the divergence expresses the first radial operator in terms of h'.
  have hdiv : ∀ y ∈ Ioo (0 : ℝ) 1, radialOp (l^2) f y =
      (-2 * Complex.I * l) * deriv h y - (l^2 : ℝ) * f y := by
    intro y hy
    have hd := (((df y).hasDerivAt.add
      ((hasDerivAt_id' y).ofReal_comp.mul (df' y).hasDerivAt)).const_mul 2).add
      ((dh y).hasDerivAt.const_mul (Complex.I * l))
    have hz := hd.unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht => (he t ht).1))
    simp only [Complex.ofReal_one] at hz
    unfold radialOp
    linear_combination 2 * hz
  intro x hx
  -- In the differentiated axial equation the shear terms sum to -R times the divergence.
  have hax : radialOp (l^2) (deriv h) x =
      Complex.I * (l * R : ℝ) * (1 - x - c : ℝ) * deriv h x +
      Complex.I * (l * R : ℝ) * deriv P x := by
    have dx := (hasDerivAt_id' x).ofReal_comp
    have dU := (((hasDerivAt_id' x).const_sub 1).sub_const c).ofReal_comp
    have dlhs := ((((dU.const_mul (Complex.I * (l * R : ℝ))).mul (dh x).hasDerivAt).sub
      ((dx.const_mul (2 * (R : ℂ))).mul (df x).hasDerivAt)).add
      ((dP x).hasDerivAt.const_mul (Complex.I * (l * R : ℝ))))
    have drhs := ((((dx.const_mul 4).mul (dh'' x).hasDerivAt).add
      ((dh' x).hasDerivAt.const_mul 4)).sub ((dh x).hasDerivAt.const_mul ((l^2 : ℝ) : ℂ)))
    have hd := dlhs.unique (drhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht => (he t ht).2.2))
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul] at hd ⊢
    unfold radialOp
    linear_combination -hd - (R : ℂ) * (he x hx).1
  rw [radialOpOn_linear hh' hf hdiv hx, hax]
  conv_lhs => rw [← (he x hx).2.1]
  rw [hdiv x hx]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination -2 * (l : ℂ)^2 * R * deriv P x * Complex.I_sq

#print axioms axisElim

end Pipeflow
