/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartModes

/-! # Symmetric energy equations on the positive radius -/

noncomputable section
namespace Pipeflow.EnergyCart

open Set Complex RegularCart
open scoped ContDiff

variable {f g w p : DiscPoint → ℂ} {n : ℤ} {a r t : ℝ}

/-- The second angular derivative includes the change of the cylindrical frame. -/
private theorem lap {b : ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn (spin f) g unitDisc) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h₂ : (r : ℂ) * D 1 g (ray r) = -(n : ℂ)^2 * f (ray r) - b) (a : ℝ) :
    D 0 (D 0 f) (ray r) + D 1 (D 1 f) (ray r) - (a : ℂ)^2 * f (ray r) =
      radialLap a n (tr f) r - b / (r : ℂ)^2 := by
  have hs := spin_second hf hg h (show r ∈ Ioo (-1 : ℝ) 1 from
    ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  have hr' := ofReal_ne_zero.mpr hr.1.ne'
  rw [radialLap, tr_deriv₂ hf, tr_deriv hf]
  simp only [tr]
  field_simp
  linear_combination (r : ℂ) * hs + h₂

/-- Restriction to the ray gives the two symmetric couplings, each with factor r. -/
theorem on_ray
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (huθ : EqOn (spin f) (fun x => I * n * f x - g x) unitDisc)
    (hvθ : EqOn (spin g) (fun x => I * n * g x + f x) unitDisc)
    (hwθ : EqOn (spin w) (fun x => I * n * w x) unitDisc)
    (hpθ : EqOn (spin p) (fun x => I * n * p x) unitDisc)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : let x := ray r
          D 0 f x + D 1 g x + I * a * w x = 0 ∧
          t * f x - (x 0 : ℂ) * w x + D 0 p x =
            (D 0 (D 0 f) x + D 1 (D 1 f) x - (a : ℂ)^2 * f x) / 81 ∧
          t * g x - (x 1 : ℂ) * w x + D 1 p x =
            (D 0 (D 0 g) x + D 1 (D 1 g) x - (a : ℂ)^2 * g x) / 81 ∧
          t * w x - ((x 0 : ℂ) * f x + (x 1 : ℂ) * g x) + I * a * p x =
            (D 0 (D 0 w) x + D 1 (D 1 w) x - (a : ℂ)^2 * w x) / 81) :
    let b := I * n
    deriv (tr f) r + (tr f r + b * tr g r) / r + I * a * tr w r = 0 ∧
    t * tr f r - r * tr w r + deriv (tr p) r =
      (radialLap a n (tr f) r - (tr f r + 2 * b * tr g r) / (r : ℂ)^2) / 81 ∧
    t * tr g r + b * tr p r / r =
      (radialLap a n (tr g) r - (tr g r - 2 * b * tr f r) / (r : ℂ)^2) / 81 ∧
    t * tr w r - r * tr f r + I * a * tr p r = radialLap a n (tr w) r / 81 := by
  have hx := ray_mem (show r ∈ Ioo (-1 : ℝ) 1 from ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  have hu := huθ hx
  have hv := hvθ hx
  have hw' := hwθ hx
  have hp' := hpθ hx
  rw [spin_ray] at hu hv hw' hp'
  have hif : ContDiff ℝ ∞ (fun x => I * n * f x) := contDiff_const.mul hf
  have hig : ContDiff ℝ ∞ (fun x => I * n * g x) := contDiff_const.mul hg
  have hiw : ContDiff ℝ ∞ (fun x => I * n * w x) := contDiff_const.mul hw
  have l₀ := lap (n := n) (b := f (ray r) + 2 * (I * n) * g (ray r))
    hf (hif.sub hg) huθ hr (by
      rw [D_sub hif hg, D_mul hf]
      linear_combination I * (n : ℂ) * hu - hv + (n : ℂ)^2 * f (ray r) * I_sq) a
  have l₁ := lap (n := n) (b := g (ray r) - 2 * (I * n) * f (ray r))
    hg (hig.add hf) hvθ hr (by
      rw [D_add hig hf, D_mul hg]
      linear_combination I * (n : ℂ) * hv + hu + (n : ℂ)^2 * g (ray r) * I_sq) a
  have l₂ := lap (n := n) (b := 0) hw hiw hwθ hr (by
    rw [D_mul hw]
    linear_combination I * (n : ℂ) * hw' + (n : ℂ)^2 * w (ray r) * I_sq) a
  have hr' := ofReal_ne_zero.mpr hr.1.ne'
  have dy : D 1 g (ray r) = (f (ray r) + I * n * g (ray r)) / r := by
    rw [eq_div_iff hr', mul_comm, hv, add_comm]
  have dp : D 1 p (ray r) = I * n * p (ray r) / r := by
    rw [eq_div_iff hr', mul_comm, hp']
  dsimp only at he ⊢
  rw [dy, dp, l₀, l₁, l₂] at he
  rw [tr_deriv hf, tr_deriv hp]
  simpa only [tr, ray, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_zero, sub_zero,
    zero_mul, add_zero, zero_div] using he

end Pipeflow.EnergyCart
