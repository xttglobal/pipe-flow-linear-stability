/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartCalculus
import Pipeflow.ModalExistRotation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Rotation laws for continuous representatives and nontriviality on a ray. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set Complex

theorem angular_pointwise {n : ℤ} {f F : DiscPoint → ℂ}
    (h : Angular n f) (hf : Continuous F) (he : F =ᵐ[discMeasure] f) :
    ∀ a, ∀ x ∈ unitDisc, F (rotate a x) = exp (I * n * a) * F x := by
  intro a
  have hr : Continuous (rotate a) := by
    rw [show rotate a = ⇑(Modal.rotLin a) from (funext (Modal.rotLin_apply a)).symm]
    exact (Modal.rotLin a).continuous_of_finiteDimensional
  have hae : (F ∘ rotate a) =ᵐ[discMeasure] (fun x => exp (I * n * a) * F x) := by
    filter_upwards [h a, he, (Modal.rotMP a).quasiMeasurePreserving.ae he] with x hx h₁ h₂
    exact h₂.trans (hx.trans (congrArg (exp (I * n * a) * ·) h₁.symm))
  exact fun _ hx => Measure.eqOn_open_of_ae_eq (μ := volume) hae disc_open
    (hf.comp hr).continuousOn (continuous_const.mul hf).continuousOn hx

private theorem polar {x : DiscPoint} (hx : x ∈ unitDisc) (hne : x ≠ 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ a, rotate a (ray r) = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hr : rotate z.arg (ray ‖z‖) = x := by
    ext i
    fin_cases i
    · simp [rotate, ray, mul_comm (Real.cos _), z]
    · simp [rotate, ray, mul_comm (Real.sin _), z]
  have hz : z ≠ 0 := by
    intro h
    apply hne
    rw [← hr, h]
    ext i
    fin_cases i <;> simp [rotate, ray]
  have hsq : ‖z‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, normSq_apply, ← sq, ← sq]
    exact hx
  exact ⟨‖z‖, ⟨norm_pos_iff.mpr hz, by nlinarith⟩, z.arg, hr⟩

theorem nonzero_on_ray {n : ℤ} {u : DiscVector} {F : Fin 3 → DiscPoint → ℂ}
    (hu : u ≠ 0) (he : ∀ i, F i =ᵐ[discMeasure] u i)
    (hpos : ∀ a, ∀ x ∈ unitDisc, F 0 (rotate a x) + I * F 1 (rotate a x) =
      exp (I * (↑(n + 1 : ℤ) : ℂ) * a) * (F 0 x + I * F 1 x))
    (hneg : ∀ a, ∀ x ∈ unitDisc, F 0 (rotate a x) - I * F 1 (rotate a x) =
      exp (I * (↑(n - 1 : ℤ) : ℂ) * a) * (F 0 x - I * F 1 x))
    (hw : ∀ a, ∀ x ∈ unitDisc, F 2 (rotate a x) = exp (I * n * a) * F 2 x) :
    ∃ r ∈ Ioo (0 : ℝ) 1, tr (F 0) r ≠ 0 ∨ tr (F 1) r ≠ 0 ∨ tr (F 2) r ≠ 0 := by
  by_contra! h
  apply hu
  have hne : ∀ᵐ x ∂discMeasure, x ≠ 0 := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  funext i
  apply Lp.ext
  filter_upwards [he i, ae_restrict_mem disc_open.measurableSet, hne, Lp.coeFn_zero ℂ 2 discMeasure]
    with x hxi hx hx₀ hz
  refine hxi.symm.trans (Eq.trans ?_ hz.symm)
  obtain ⟨r, hr, a, rfl⟩ := polar hx hx₀
  have hm := ray_mem (show r ∈ Ioo (-1 : ℝ) 1 from ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  obtain ⟨h₀, h₁, h₂⟩ := h r hr
  unfold tr at h₀ h₁ h₂
  have hp := hpos a _ hm
  have hn := hneg a _ hm
  simp only [h₀, h₁, mul_zero, add_zero, sub_zero] at hp hn
  fin_cases i
  · change F 0 (rotate a (ray r)) = 0
    linear_combination hp / 2 + hn / 2
  · change F 1 (rotate a (ray r)) = 0
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hp / 2 - hn / 2
  · change F 2 (rotate a (ray r)) = 0
    exact (hw a _ hm).trans (by rw [h₂, mul_zero])

end Pipeflow.RegularCart
