/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set

/-- Extend the integrand by its endpoint values before taking a primitive. -/
private theorem endPrimitive {r : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 1)) (c : ℂ) :
    ∃ H : ℝ → ℂ, H 0 = c ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (r t) t := by
  let R := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Icc 0 1).restrict r)
  have hR : Continuous R := hr.restrict.Icc_extend'
  refine ⟨fun t => c + ∫ s in (0 : ℝ)..t, R s, by simp, ?_⟩
  intro t ht
  have hd := intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable 0 t)
    hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  refine (hd.const_add c).congr_deriv ?_
  exact IccExtend_of_mem zero_le_one ((Icc 0 1).restrict r) ht

/-- Reduction of order using a nonvanishing solution, with prescribed value and flux. -/
theorem endColumns {y b w σ lam : ℝ} {f p : ℝ → ℂ} (hy : 0 < y) (hcap : y ≤ 5/8)
    (hf : EndSystem y b w σ lam f p) (hn : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) (v q : ℂ) :
    ∃ g, EndColumn y b w σ lam v q g := by
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (endX y t : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold endX
    exact ne_of_gt (by linarith [mul_nonneg hy.le ht.1])
  have hc : ContinuousOn (fun t => (endX y t : ℂ)) (Icc 0 1) := by
    unfold endX
    fun_prop
  let a := q * f 0 - v * p 0
  have hr : ContinuousOn (fun t => a / ((endX y t : ℂ) * f t ^ 2)) (Icc 0 1) :=
    continuousOn_const.div (hc.mul (hf.1.pow 2))
      (fun t ht => mul_ne_zero (hx t ht) (pow_ne_zero 2 (hn t ht)))
  obtain ⟨H, hH0, hH'⟩ := endPrimitive hr (v / f 0)
  have hH : ContinuousOn H (Icc 0 1) :=
    fun t ht => (hH' t ht).continuousAt.continuousWithinAt
  have h0 := hn 0 (left_mem_Icc.mpr zero_le_one)
  refine ⟨fun t => f t * H t, fun t => p t * H t + a / f t,
    ⟨hf.1.mul hH, (hf.2.1.mul hH).add (continuousOn_const.div hf.1 hn), ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨df, dp⟩ := hf.2.2 t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have dH := hH' t ht'
    have hft := hn t ht'
    have hxt := hx t ht'
    constructor
    · refine (df.mul dH).congr_deriv ?_
      field_simp
    · refine ((dp.mul dH).add ((hasDerivAt_const t a).div df hft)).congr_deriv ?_
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  · change f 0 * H 0 = v
    rw [hH0, mul_div_cancel₀ _ h0]
  · change p 0 * H 0 + a / f 0 = q
    rw [hH0]
    unfold a
    field_simp
    ring

#print axioms endColumns

end Pipeflow
