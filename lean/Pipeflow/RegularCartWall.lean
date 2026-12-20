/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartWeak
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The zero-extension derivative forces the smooth trace at the wall to vanish. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set Complex Metric
open scoped ContDiff

private def Q (δ : ℝ) (x : DiscPoint) : ℝ := δ ^ 2 - (x 0 - 1) ^ 2 - x 1 ^ 2

private def bump (δ : ℝ) (x : DiscPoint) : ℂ := expNegInvGlue (Q δ x)

private theorem smooth_bump (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp
    (show ContDiff ℝ ∞ (Q δ) by unfold Q; fun_prop))

private theorem bump_support {δ : ℝ} (hδ : 0 < δ) :
    tsupport (bump δ) ⊆ closedBall (ray 1) δ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hq : 0 < Q δ x := by
    by_contra! hn
    exact hx (by simp [bump, expNegInvGlue.zero_of_nonpos hn])
  unfold Q at hq
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ hδ.le
  fin_cases i
  · change (x 0 - 1) ^ 2 ≤ δ ^ 2
    linarith [sq_nonneg (x 1)]
  · change (x 1 - 0) ^ 2 ≤ δ ^ 2
    rw [sub_zero]
    linarith [sq_nonneg (x 0 - 1)]

private theorem bump_deriv (δ : ℝ) (x : DiscPoint) :
    (D 0 (bump δ) x).re = ((Q δ x)⁻¹ ^ 2 * expNegInvGlue (Q δ x)) * (2 * (1 - x 0)) := by
  let v : DiscPoint := Pi.single 0 1
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hb : HasDerivAt (fun t : ℝ => bump δ (x + t • v)) (D 0 (bump δ) x) 0 :=
    (((smooth_bump δ).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd (by simp)
  have hq : HasDerivAt (fun t : ℝ => Q δ (x + t • v)) (2 * (1 - x 0)) 0 := by
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).sub_const 1).pow 2).const_sub
      (δ ^ 2)).sub_const (x 1 ^ 2)
    rw [show 2 * (1 - x 0) = -(2 * (x 0 - 1)) by ring]
    simpa [v, Q, Pi.single_apply] using! h
  have hg : HasDerivAt expNegInvGlue ((Q δ x)⁻¹ ^ 2 * expNegInvGlue (Q δ x)) (Q δ x) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (Q δ x)
  rw [hb.unique (hg.comp_of_eq 0 hq (by simp)).ofReal_comp, ofReal_re]

private theorem bump_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, D 0 (bump δ) x ∂discMeasure) ≠ 0 := by
  letI : IsLocallyFiniteMeasure discMeasure := by unfold discMeasure; infer_instance
  have k : HasCompactSupport (bump δ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bump_support hδ)
  have hc := (smooth_D (smooth_bump δ) 0).continuous
  have hi : Integrable (D 0 (bump δ)) discMeasure :=
    hc.integrable_of_hasCompactSupport (k.fderiv_apply ℝ _)
  have hn : 0 ≤ᵐ[discMeasure] (fun x => (D 0 (bump δ) x).re) := by
    filter_upwards [ae_restrict_mem disc_open.measurableSet] with x hx
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    rw [Pi.zero_apply, bump_deriv]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 1)])
  intro hz
  have hi₀ : (∫ x, (D 0 (bump δ) x).re ∂discMeasure) = 0 := by
    exact (reCLM.integral_comp_comm hi).trans (by rw [hz, map_zero])
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi.re).mp hi₀
  have he := Measure.eqOn_open_of_ae_eq (μ := volume) hae disc_open
    (reCLM.continuous.comp hc).continuousOn continuous_const.continuousOn
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hεδ, hε₁⟩ := lt_min_iff.mp hε'
  have hm : ray (1 - ε) ∈ unitDisc := ray_mem ⟨by linarith, by linarith⟩
  have hq : 0 < Q δ (ray (1 - ε)) := by
    simp only [Q, ray, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hp : 0 < (D 0 (bump δ) (ray (1 - ε))).re := by
    rw [bump_deriv]
    exact mul_pos (mul_pos (by positivity) (expNegInvGlue.pos_of_pos hq))
      (by change 0 < 2 * (1 - (1 - ε)); linarith)
  exact hp.ne' (he hm)

/-- A local test near the end of the radius extracts the no-slip boundary condition. -/
theorem at_wall {u v : DiscScalar} {f : DiscPoint → ℂ} (h : DiscD True 0 u v)
    (hf : ContDiff ℝ ∞ f) (he : f =ᵐ[discMeasure] u) : tr f 1 = 0 := by
  by_contra hn
  change f (ray 1) ≠ 0 at hn
  obtain ⟨δ, hδ, hne⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hf.continuous.continuousAt.eventually_ne hn)
  have hs := bump_support hδ
  have k : HasCompactSupport (bump δ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  let φ := fun x => bump δ x * (f x)⁻¹
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (bump δ)
    · exact (smooth_bump δ).contDiffAt.mul (hf.contDiffAt.inv (hne (hs hx)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [φ, hy]
  have hprod : (fun y => φ y * f y) = bump δ := by
    funext y
    by_cases hy : y ∈ tsupport (bump δ)
    · unfold φ
      rw [mul_assoc,
        inv_mul_cancel₀ (hne (hs hy)), mul_one]
    · simp [φ, image_eq_zero_of_notMem_tsupport hy]
  have hz := boundary_test h hf he hφ (k.mul_right (f' := f⁻¹))
  rw [hprod] at hz
  exact bump_integral hδ hz

end Pipeflow.RegularCart
