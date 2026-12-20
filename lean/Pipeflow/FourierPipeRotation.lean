/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistPull
import Pipeflow.ModalGraphWeak
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Fourier.AddCircle

/-! # The circle action on the cross section -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Complex Modal Real
open scoped ComplexConjugate

abbrev Angle := AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

def angle (θ : Angle) : ℝ := AddCircle.equivIco (2 * π) 0 θ

lemma coe_angle (θ : Angle) : (angle θ : Angle) = θ := AddCircle.coe_equivIco

lemma periodic_angle {E : Type} {f : ℝ → E} (h : Function.Periodic f (2 * π))
    (t : ℝ) : f (angle t) = f t := by
  rw [← h.lift_coe (angle t), coe_angle, h.lift_coe]

lemma continuous_angle {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (h : Function.Periodic f (2 * π)) (hc : Continuous f) :
    Continuous (fun θ : Angle => f (angle θ)) :=
  AddCircle.liftIco_zero_continuous (by simpa using (h 0).symm) hc.continuousOn

lemma pull_periodic (f : DiscScalar) : Function.Periodic (fun t => pull t f) (2 * π) := by
  intro t
  apply Lp.ext
  filter_upwards [pull_ae (t + 2 * π) f, pull_ae t f] with x h k
  simp only [h, k, rotate, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma pull_cont (f : DiscScalar) : Continuous (fun t : ℝ => pull t f) := by
  let r : ℝ → C(DiscPoint, DiscPoint) := fun t => ⟨rotate t, (rotSmooth t).continuous⟩
  have hr : Continuous r := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.uncurry, r, rotate] <;> fun_prop
  letI : discMeasure.InnerRegularCompactLTTop := by unfold discMeasure; infer_instance
  have hf : Continuous (fun _ : ℝ => f) := continuous_const
  exact hf.compMeasurePreservingLp hr (μ := discMeasure) (fun t => rotMP t) (by simp)

lemma pull_add (s t : ℝ) (f : DiscScalar) : pull (s+t) f = pull s (pull t f) := by
  apply Lp.ext
  filter_upwards [pull_ae (s+t) f, pull_ae s (pull t f),
    (rotMP s).quasiMeasurePreserving.ae (pull_ae t f)] with x h k l
  rw [h, k, l]
  congr 1
  ext i
  fin_cases i <;> simp [rotate, Real.cos_add, Real.sin_add] <;> ring

lemma pull_id (f : DiscScalar) : pull 0 f = f := by
  apply Lp.ext
  filter_upwards [pull_ae 0 f] with x h
  rw [h]
  congr 1
  ext i
  fin_cases i <;> simp [rotate]

lemma act_periodic (u : Vel) : Function.Periodic (fun t => act t u) (2 * π) := by
  intro t
  have h (f : DiscScalar) : pull (t + 2 * π) f = pull t f := pull_periodic f t
  ext i : 1
  fin_cases i <;> simp [act_zero, act_one, act_two, h, C, D]

lemma act_cont (u : Vel) : Continuous (fun t : ℝ => act t u) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => DiscScalar)).comp
    (f := fun t : ℝ => (act t u).ofLp)
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul (pull_cont (u 0)) |>.add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul (pull_cont (u 1)))
  · exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul (pull_cont (u 1)) |>.sub
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul (pull_cont (u 0)))
  · exact pull_cont (u 2)

lemma act_add (s t : ℝ) (u : Vel) : act (s+t) u = act s (act t u) := by
  ext i : 1
  fin_cases i <;>
    simp [act_zero, act_one, act_two, pull_add, C, D, Real.cos_add, Real.sin_add] <;>
    module

lemma act_id (u : Vel) : act 0 u = u := by
  ext i : 1
  fin_cases i <;> simp [act_zero, act_one, act_two, pull_id, C, D]

lemma act_inner (t : ℝ) (u v : Vel) : inner ℂ (act t u) (act t v) = inner ℂ u v := by
  have hp (f g : DiscScalar) : inner ℂ (pull t f) (pull t g) = inner ℂ f g :=
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (rotate t) (rotMP t)).inner_map_map f g
  simp only [PiLp.inner_apply, Fin.sum_univ_three, act_zero, act_one, act_two, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hp, C, D, Complex.conj_ofReal]
  linear_combination (inner ℂ (u 0) (v 0) + inner ℂ (u 1) (v 1)) * trig t

lemma act_norm (t : ℝ) (u : Vel) : ‖act t u‖ = ‖u‖ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (act t)).mpr (act_inner t) u

lemma act_shift (θ φ : Angle) (u : Vel) :
    act (angle (θ + φ)) u = act (angle θ) (act (angle φ) u) := by
  rw [← act_add, ← periodic_angle (act_periodic u) (angle θ + angle φ),
    AddCircle.coe_add, coe_angle, coe_angle]

lemma pull_shift (θ φ : Angle) (f : DiscScalar) :
    pull (angle (θ + φ)) f = pull (angle θ) (pull (angle φ) f) := by
  rw [← pull_add, ← periodic_angle (pull_periodic f) (angle θ + angle φ),
    AddCircle.coe_add, coe_angle, coe_angle]

lemma fourier_chi (n : ℤ) (t : ℝ) : fourier n (t : Angle) = chi n t := by
  rw [fourier_coe_apply, chi, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end Pipeflow.FourierPipe
