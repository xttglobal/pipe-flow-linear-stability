/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinRotation
import Pipeflow.ModalGraphForces

/-! # The radial velocity in the axisymmetric sector -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal

variable {a : ℝ} {u : DiscVector} {p : DiscScalar} {d : Fin 2 → DiscVector}

private lemma azimuthal (ht : ModeType 0 u p) :
    coord 0 (u 1) - coord 1 (u 0) ∈ Graph.angular 0 := by
  have he : ⇑(coord 0 (u 1) - coord 1 (u 0)) =ᵐ[discMeasure]
      fun x => (x 0 : ℂ) * u 1 x - (x 1 : ℂ) * u 0 x := by
    filter_upwards [coord_ae 0 (u 1), coord_ae 1 (u 0),
      Lp.coeFn_sub (coord 0 (u 1)) (coord 1 (u 0))] with x h0 h1 hs
    rw [hs, Pi.sub_apply, h0, h1]
  apply (Graph.angular_iff he).mp
  intro t
  filter_upwards [Graph.rotated ht t] with x hx
  rw [hx.1, hx.2]
  simp [rotate, chi, C, D]
  have e := trig t
  simp only [C, D, ofReal_cos, ofReal_sin] at e
  linear_combination ((x 0 : ℂ) * u 1 x - (x 1 : ℂ) * u 0 x) * e

private lemma commute (v : DiscScalar) :
    coord 0 (coord 1 v) = coord 1 (coord 0 v) := by
  apply Lp.ext
  filter_upwards [coord_ae 0 (coord 1 v), coord_ae 1 (coord 0 v),
    coord_ae 0 v, coord_ae 1 v] with x h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  ring

private def rad (v : DiscScalar) := coord 0 (coord 0 v) + coord 1 (coord 1 v)

private lemma radial (ht : ModeType 0 u p) (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdiv : d 0 0 + d 1 1 + (I * a) • u 2 = 0) :
    ∃ dw : Fin 2 → DiscScalar,
      (∀ i, DiscD True i (coord 0 (u 0) + coord 1 (u 1)) (dw i)) ∧
      coord 0 (dw 0) + coord 1 (dw 1) = -((I * a) • rad (u 2)) := by
  let D := fun (i k : Fin 2) (j : Fin 3) =>
    coord k (d i j) + (if i = k then (1 : ℂ) else 0) • u j
  let dw := fun i => D i 0 0 + D i 1 1
  let da := fun i => D i 0 1 - D i 1 0
  have ha : ∀ i, DiscD True i (coord 0 (u 1) - coord 1 (u 0)) (da i) :=
    fun i => weak_sub (weak_coord (hd i 1) 0) (weak_coord (hd i 0) 1)
  have hz := angular_deriv (azimuthal ht) ha
  simp only [Int.cast_zero, mul_zero, zero_smul] at hz
  refine ⟨dw, fun i => weak_add (weak_coord (hd i 0) 0) (weak_coord (hd i 1) 1), ?_⟩
  calc
    _ = coord 0 (dw 0) + coord 1 (dw 1) + (coord 0 (da 1) - coord 1 (da 0)) := by rw [hz, add_zero]
    _ = rad (d 0 0 + d 1 1) := by
      simp [dw, da, D, rad, commute]
      abel
    _ = _ := by rw [eq_neg_of_add_eq_zero_left hdiv]; simp [rad, smul_add]; abel

private lemma rad_le (v : DiscScalar) : ‖rad v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Graph.inDisc, Lp.coeFn_add (coord 0 (coord 0 v)) (coord 1 (coord 1 v)),
    coord_ae 0 (coord 0 v), coord_ae 1 (coord 1 v), coord_ae 0 v, coord_ae 1 v]
    with x hx he h0 h1 h2 h3
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  rw [rad, he, Pi.add_apply, h0, h1, h2, h3, ← mul_assoc, ← mul_assoc, ← add_mul, ← sq, ← sq,
    ← ofReal_pow, ← ofReal_pow, ← ofReal_add, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.le

private lemma reflection (v w : DiscScalar) (h : ‖w‖^2 = (inner ℂ w ((I*a) • rad v)).re) :
    (2 * inner ℂ v w).re ≤ |a| * ‖v‖^2 := by
  let b := (I*a) • rad v
  have hb : ‖b‖ ≤ |a| * ‖v‖ := by
    simp only [b, norm_smul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (rad_le v) (abs_nonneg _)
  have hi : (inner ℂ v b).re = 0 := by
    unfold b
    rw [inner_smul_right, rad, inner_add_right, coord_symm 0 v,
      coord_symm 1 v, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [sq]
  have he : ‖(2 : ℂ) • w - b‖ = ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_ofNat, inner_smul_left, map_ofNat]
    change (2 * ‖w‖)^2 - 2 * (2 * inner ℂ w b).re + ‖b‖^2 = ‖b‖^2
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    change ‖w‖^2 = (inner ℂ w b).re at h
    linarith
  have hl := (re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v ((2 : ℂ) • w - b))
  rw [he, inner_sub_right, inner_smul_right, sub_re, hi, sub_zero] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring))

/-- The real shear work vanishes with the axial frequency. -/
lemma axis_le
    (hGreen : ∀ i v w dv (dw : Fin 2 → DiscScalar), DiscD True i v dv →
      (∀ j, DiscD False j w (dw j)) → inner ℂ v (dw i) = -inner ℂ dv w)
    (ht : ModeType 0 u p) (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdiv : d 0 0 + d 1 1 + (I * a) • u 2 = 0) :
    (work u).re ≤ |a| * discSize u ^ 2 := by
  let w := coord 0 (u 0) + coord 1 (u 1)
  obtain ⟨dw,hdw,he⟩ := radial ht hd hdiv
  have hi (i : Fin 2) : 2 * (inner ℂ w (coord i (dw i))).re = -‖w‖^2 := by
    let D := fun j => coord i (dw j) + (if j = i then (1 : ℂ) else 0) • w
    have h := hGreen i w (coord i w) _ D (hdw i)
      (fun j => Graph.weak_interior (weak_coord (hdw j) i))
    simp only [D, ↓reduceIte, one_smul, inner_add_right, inner_self_eq_norm_sq_to_K] at h
    rw [← inner_conj_symm (dw i) (coord i w), ← coord_symm] at h
    have hh := congrArg Complex.re h
    rw [add_re, neg_re, conj_re] at hh
    simp [sq] at hh
    linarith
  have h : ‖w‖^2 = (inner ℂ w ((I*a) • rad (u 2))).re := by
    rw [← neg_eq_iff_eq_neg.mpr he, inner_neg_right, inner_add_right, neg_re, add_re]
    linarith only [hi 0, hi 1]
  refine (reflection _ _ h).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [size_sq]
  exact le_add_of_nonneg_left (by positivity)

end Pipeflow.DecayWork
