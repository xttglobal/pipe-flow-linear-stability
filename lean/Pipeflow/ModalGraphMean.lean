/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphPrincipal
import Pipeflow.ModalExistDomain
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Constants, pressure normalization and the compatibility condition -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Filter Set Complex Modal
open scoped ContDiff Topology

def total : DiscScalar →L[ℂ] ℂ := innerSL ℂ oneField

lemma total_eq (f : DiscScalar) : total f = ∫ x, f x ∂discMeasure := by
  rw [total, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [one_ae] with x hx
  simp [RCLike.inner_apply, hx]

lemma total_ne : total oneField ≠ 0 := by
  have hp : 0 < discMeasure univ := by
    rw [discMeasure, Measure.restrict_apply_univ]
    exact Graph.discOpen.measure_pos _ ⟨0, origin_mem⟩
  rw [total_eq, integral_congr_ae one_ae, integral_const, Measure.real,
    Complex.real_smul, mul_one]
  exact ofReal_ne_zero.mpr (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'

lemma total_pull (t : ℝ) (f : DiscScalar) : total (pull t f) = total f := by
  rw [total_eq, total_eq, integral_congr_ae (pull_ae t f)]
  exact (rotMP t).integral_comp (rotHomeo t).toMeasurableEquiv.measurableEmbedding f

lemma total_nonaxis {n : ℤ} (hn : n ≠ 0) {f : DiscScalar} (h : f ∈ angular n) :
    total f = 0 := by
  let t := Real.pi / n
  have hχ : chi n t = -1 := by
    unfold chi t
    rw [ofReal_div, ofReal_intCast, show I * n * ((Real.pi : ℂ) / n) = Real.pi * I by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      field_simp <;> ring, exp_pi_mul_I]
  have hh := total_pull t f
  rw [mem_angular.mp h t, hχ, map_smul, smul_eq_mul] at hh
  linear_combination -hh / 2

lemma disc_cutoff : ∃ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    ∀ x ∈ unitDisc, φ x = 1 ∧ fderiv ℝ φ x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let r : DiscPoint → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2
  let φ : DiscPoint → ℂ := fun x => b (r x)
  have hone (x : DiscPoint) (hx : x ∈ unitDisc) : φ x = 1 := by
    have hm : r x ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by unfold r; positivity)]
      exact le_of_lt hx
    exact (congrArg Complex.ofReal (b.one_of_mem_closedBall hm)).trans ofReal_one
  refine ⟨φ, ?_, ?_, fun x hx => ⟨hone x hx, ?_⟩⟩
  · exact Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (show ContDiff ℝ ∞ r by unfold r; fun_prop))
  · refine (show IsCompact (Icc (fun _ : Fin 2 => (-2 : ℝ)) (fun _ => 2)) from isCompact_Icc).of_isClosed_subset (isClosed_tsupport φ)
      (closure_minimal (t := Icc (fun _ => -2) (fun _ => 2)) ?_ isClosed_Icc)
    intro x hx
    have hr : r x < 2 := by
      by_contra! hf
      have he : b (r x) = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact hf.trans (le_abs_self _))
      exact hx (by simp [φ, he])
    unfold r at hr
    constructor <;> intro i <;> fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have he : φ =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem (Graph.discOpen.mem_nhds hx) fun y hy => hone y hy
    rw [he.fderiv_eq]
    simp

lemma total_deriv {i : Fin 2} {f g : DiscScalar} (h : DiscD True i f g) : total g = 0 := by
  obtain ⟨φ,hd,hk,he⟩ := disc_cutoff
  have h₁ : (∫ x, φ x * g x ∂discMeasure) = total g := by
    rw [total_eq]
    apply integral_congr_ae
    filter_upwards [inDisc] with x hx using by simp [(he x hx).1]
  have h₂ : (∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂discMeasure) = 0 := by
    rw [← integral_zero DiscPoint ℂ (μ := discMeasure)]
    apply integral_congr_ae
    filter_upwards [inDisc] with x hx using by simp [(he x hx).2]
  rw [← h₁, h φ hd hk (Or.inl trivial), h₂, neg_zero]

end Pipeflow.Graph

