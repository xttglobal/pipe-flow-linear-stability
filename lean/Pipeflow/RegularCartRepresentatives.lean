/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartAngular
import Pipeflow.RegularCartAxis
import Pipeflow.RegularCartModes
import Pipeflow.RegularCartWall

/-! Smooth representatives of a Cartesian eigenpair give a radial eigenpair. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set Complex
open scoped ContDiff

variable {R a : ℝ} {n : ℤ} {s : ℂ}
  {u : DiscVector} {p : DiscScalar} {d : Fin 2 → DiscVector}
  {dd : Fin 2 → Fin 2 → DiscVector} {dp : Fin 2 → DiscScalar}
  {F : Fin 3 → DiscPoint → ℂ} {P : DiscPoint → ℂ}

private theorem on_disc {f g : DiscPoint → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[discMeasure] g) : EqOn f g unitDisc :=
  Measure.eqOn_open_of_ae_eq (μ := volume) h disc_open hf.continuousOn hg.continuousOn

theorem radial_of_smooth
    (whitney : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Even f →
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2))
    (hu : u ≠ 0) (hm : ModeType n u p)
    (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdd : ∀ i k j, DiscD False k (d i j) (dd i k j))
    (hdp : ∀ i, DiscD False i p (dp i))
    (he : ∀ᵐ x ∂discMeasure,
      let z := s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
      let W := (x 0 : ℂ)*u 0 x + (x 1 : ℂ)*u 1 x
      let G : Fin 3 → ℂ := ![dp 0 x, dp 1 x, I * a * p x]
      d 0 0 x + d 1 1 x + I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, z * u j x - (if j = 2 then 2 * W else 0) + G j =
        (dd 0 0 j x + dd 1 1 j x - (a : ℂ)^2 * u j x) / R)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hP : ContDiff ℝ ∞ P)
    (eF : ∀ j, F j =ᵐ[discMeasure] u j) (eP : P =ᵐ[discMeasure] p) :
    RadialEigen R a n s := by
  have hi : ContDiff ℝ ∞ (fun x => I * F 1 x) := contDiff_const.mul (hF 1)
  have hpos := angular_pointwise hm.1 ((hF 0).add hi).continuous (by
    filter_upwards [eF 0, eF 1] with x h₀ h₁
    simp only [h₀, h₁])
  have hneg := angular_pointwise hm.2.1 ((hF 0).sub hi).continuous (by
    filter_upwards [eF 0, eF 1] with x h₀ h₁
    simp only [h₀, h₁])
  have hw := angular_pointwise hm.2.2.1 (hF 2).continuous (eF 2)
  have hp := angular_pointwise hm.2.2.2 hP.continuous eP
  have wall (j : Fin 3) := at_wall (hd 0 j) (hF j) (eF j)
  refine ⟨tr (F 0), tr (F 1), tr (F 2), tr P, ?_, nonzero_on_ray hu eF hpos hneg hw⟩
  refine ⟨axis_regular whitney ((hF 0).add hi) hpos, axis_regular whitney ((hF 0).sub hi) hneg,
    axis_regular whitney (hF 2) hw, axis_regular whitney hP hp, wall 0, wall 1, wall 2, ?_⟩
  have eD (i j) := identify_D (hd i j) (hF j) (eF j)
  have eDD (i j) := identify_D (hdd i i j) (smooth_D (hF j) i) (eD i j)
  have eDP (i) := identify_D (hdp i) hP eP
  have cF (j) := (hF j).continuous
  have cP := hP.continuous
  have cD (i j) := (smooth_D (hF j) i).continuous
  have cDD (i j) := (smooth_D (smooth_D (hF j) i) i).continuous
  have cDP (i) := (smooth_D hP i).continuous
  let Z := fun x : DiscPoint => s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
  let B := fun j x => (D 0 (D 0 (F j)) x + D 1 (D 1 (F j)) x - (a : ℂ)^2 * F j x) / R
  have cZ : Continuous Z := by unfold Z; fun_prop
  have cB (j) : Continuous (B j) :=
    (((cDD 0 j).add (cDD 1 j)).sub (continuous_const.mul (cF j))).div_const _
  have ediv : EqOn (fun x => D 0 (F 0) x + D 1 (F 1) x + I * a * F 2 x)
      (fun _ => 0) unitDisc := by
    apply on_disc (((cD 0 0).add (cD 1 1)).add (continuous_const.mul (cF 2))) continuous_const
    filter_upwards [he, eD 0 0, eD 1 1, eF 2] with x hx h₀ h₁ h₂
    simpa only [Pi.add_apply, Pi.mul_apply, h₀, h₁, h₂] using hx.1
  have eq₀ : EqOn (fun x => Z x * F 0 x + D 0 P x) (B 0) unitDisc := by
    apply on_disc ((cZ.mul (cF 0)).add (cDP 0)) (cB 0)
    filter_upwards [he, eF 0, eDD 0 0, eDD 1 0, eDP 0] with x hx h₀ h₁ h₂ h₃
    simpa [Z, B, h₀, h₁, h₂, h₃] using hx.2 0
  have eq₁ : EqOn (fun x => Z x * F 1 x + D 1 P x) (B 1) unitDisc := by
    apply on_disc ((cZ.mul (cF 1)).add (cDP 1)) (cB 1)
    filter_upwards [he, eF 1, eDD 0 1, eDD 1 1, eDP 1] with x hx h₀ h₁ h₂ h₃
    simpa [Z, B, h₀, h₁, h₂, h₃] using hx.2 1
  have eq₂ : EqOn (fun x => Z x * F 2 x - 2 * ((x 0 : ℂ)*F 0 x + (x 1 : ℂ)*F 1 x) +
      I * a * P x) (B 2) unitDisc := by
    refine on_disc ?_ (cB 2) ?_
    · fun_prop
    filter_upwards [he, eF 0, eF 1, eF 2, eDD 0 2, eDD 1 2, eP]
      with x hx h₀ h₁ h₂ h₃ h₄ h₅
    simpa [Z, B, h₀, h₁, h₂, h₃, h₄, h₅] using hx.2 2
  obtain ⟨h₀, h₁⟩ := vector_spin (hF 0) (hF 1) hpos hneg
  intro r hr
  have hx := ray_mem (show r ∈ Ioo (-1 : ℝ) 1 from ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  exact cylindrical_equations (hF 0) (hF 1) (hF 2) hP h₀ h₁
    (fun _ => spin_eigen (hF 2) hw) (fun _ => spin_eigen hP hp) hr
    ⟨ediv hx, eq₀ hx, eq₁ hx, eq₂ hx⟩

end Pipeflow.RegularCart
