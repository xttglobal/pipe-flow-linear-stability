/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroCurrent
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Pipeflow

open Set ComplexConjugate

/-- The real current vanishes at the axis and is nondecreasing. Its sign
makes the squared modulus nondecreasing, so a nontrivial branch stays
nonzero at every positive radius. -/
theorem zeroMonotone {L κ c : ℝ} {Ω p : ℝ → ℂ} (hL : 0 ≤ L) (h : ZeroRadial L κ c Ω p) :
    MonotoneOn (fun x => ‖Ω x‖) (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (p x * conj (Ω x)).re) ∧
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 < ‖Ω x‖ := by
  obtain ⟨hΩ, hp, _, hp₀, hderiv, hne⟩ := h
  have hcur := fun (x : ℝ) (hx : x ∈ Ioo 0 1) =>
    zeroCurrent hx.1 (hderiv x hx).1 (hderiv x hx).2
  have hmono : MonotoneOn (fun x => 2 * (p x * conj (Ω x)).re) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn'
        (hp.mul (Complex.continuous_conj.comp_continuousOn' hΩ)))) ?_ ?_ <;> rw [interior_Icc]
    · exact fun x hx => (hcur x hx).2.1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hcur x hx).2.1.deriv]
      exact add_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hx.1.le)
        (div_nonneg (mul_nonneg (add_nonneg (one_div_nonneg.mpr hx.1.le) hL)
          (sq_nonneg _)) zero_le_two)
  have hJ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * (p x * conj (Ω x)).re := by
    intro x hx
    simpa [hp₀] using hmono (left_mem_Icc.mpr zero_le_one) hx hx.1
  have hsq : MonotoneOn (fun x => ‖Ω x‖ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hΩ.norm.pow 2) ?_ ?_ <;> rw [interior_Icc]
    · exact fun x hx => (hcur x hx).1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hcur x hx).1.deriv]
      exact div_nonneg (hJ x ⟨hx.1.le, hx.2.le⟩) hx.1.le
  have hm : MonotoneOn (fun x => ‖Ω x‖) (Icc 0 1) :=
    fun _ hx _ hy hxy => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq hx hy hxy)
  refine ⟨hm, fun x hx => nonneg_of_mul_nonneg_right (hJ x hx) two_pos, ?_⟩
  intro x hx
  obtain ⟨y, hy, hΩy⟩ := hne x hx.1
  exact (norm_pos_iff.mpr hΩy).trans_le
    (hm ⟨hy.1.le, hy.2.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hy.2.le)

#print axioms zeroMonotone

end Pipeflow
