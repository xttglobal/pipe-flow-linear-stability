/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Reduction of Cartesian momentum and divergence on the positive radius -/

noncomputable section
namespace Pipeflow.RegularCart

open Set Complex
open scoped ContDiff

variable {f g w p : DiscPoint → ℂ} {n : ℤ} {R a r : ℝ} {s : ℂ}

/-- The two shifted scalar characters give the generator on the vector field. -/
theorem vector_spin (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ b, ∀ x ∈ unitDisc, f (rotate b x) + I * g (rotate b x) =
      exp (I * (↑(n + 1 : ℤ) : ℂ) * b) * (f x + I * g x))
    (hneg : ∀ b, ∀ x ∈ unitDisc, f (rotate b x) - I * g (rotate b x) =
      exp (I * (↑(n - 1 : ℤ) : ℂ) * b) * (f x - I * g x)) :
    EqOn (spin f) (fun x => I * n * f x - g x) unitDisc ∧
    EqOn (spin g) (fun x => I * n * g x + f x) unitDisc := by
  have hi : ContDiff ℝ ∞ (fun x => I * g x) := contDiff_const.mul hg
  have pair : ∀ x ∈ unitDisc, spin f x = I * n * f x - g x ∧
      spin g x = I * n * g x + f x := by
    intro x hx
    have hp := spin_eigen (hf.add hi) hpos hx
    have hm := spin_eigen (hf.sub hi) hneg hx
    simp only [spin, D_add hf hi, D_sub hf hi, D_mul hg, Int.cast_add, Int.cast_one,
      Int.cast_sub] at hp hm
    unfold spin
    constructor
    · linear_combination hp / 2 + hm / 2 + g x * I_sq
    · apply mul_left_cancel₀ I_ne_zero
      linear_combination hp / 2 - hm / 2
  exact ⟨fun x hx => (pair x hx).1, fun x hx => (pair x hx).2⟩

private theorem lap_transform {t : ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn (spin f) g unitDisc) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h₂ : (r : ℂ) * D 1 g (ray r) = -(n : ℂ)^2 * f (ray r) - t) (a : ℝ) :
    D 0 (D 0 f) (ray r) + D 1 (D 1 f) (ray r) - (a : ℂ)^2 * f (ray r) =
      radialLap a n (tr f) r - t / (r : ℂ)^2 := by
  have hs := spin_second hf hg h (show r ∈ Ioo (-1 : ℝ) 1 from
    ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  have hr' := ofReal_ne_zero.mpr hr.1.ne'
  have ht : D 1 (D 1 f) (ray r) =
      ((r : ℂ) * D 0 f (ray r) - (n : ℂ)^2 * f (ray r) - t) / (r : ℂ)^2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr')]
    linear_combination (r : ℂ) * hs + h₂
  rw [ht, radialLap, tr_deriv₂ hf, tr_deriv hf]
  simp only [tr]
  field_simp
  ring

theorem cylindrical_equations
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (huθ : EqOn (spin f) (fun x => I * n * f x - g x) unitDisc)
    (hvθ : EqOn (spin g) (fun x => I * n * g x + f x) unitDisc)
    (hwθ : EqOn (spin w) (fun x => I * n * w x) unitDisc)
    (hpθ : EqOn (spin p) (fun x => I * n * p x) unitDisc)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : let x := ray r
          let z := s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
          D 0 f x + D 1 g x + I * a * w x = 0 ∧
          z * f x + D 0 p x = (D 0 (D 0 f) x + D 1 (D 1 f) x - (a : ℂ)^2 * f x) / R ∧
          z * g x + D 1 p x = (D 0 (D 0 g) x + D 1 (D 1 g) x - (a : ℂ)^2 * g x) / R ∧
          z * w x - 2 * ((x 0 : ℂ) * f x + (x 1 : ℂ) * g x) + I * a * p x =
            (D 0 (D 0 w) x + D 1 (D 1 w) x - (a : ℂ)^2 * w x) / R) :
    let z := s + I * a * profile r
    let b := I * n
    deriv (tr f) r + (tr f r + b * tr g r) / r + I * a * tr w r = 0 ∧
    z * tr f r + deriv (tr p) r =
      (radialLap a n (tr f) r - (tr f r + 2 * b * tr g r) / (r : ℂ)^2) / R ∧
    z * tr g r + b * tr p r / r =
      (radialLap a n (tr g) r - (tr g r - 2 * b * tr f r) / (r : ℂ)^2) / R ∧
    z * tr w r - 2 * r * tr f r + I * a * tr p r = radialLap a n (tr w) r / R := by
  have hx := ray_mem (show r ∈ Ioo (-1 : ℝ) 1 from ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  have hu := huθ hx
  have hv := hvθ hx
  have hw' := hwθ hx
  have hp' := hpθ hx
  rw [spin_ray] at hu hv hw' hp'
  have hif : ContDiff ℝ ∞ (fun x => I * n * f x) := contDiff_const.mul hf
  have hig : ContDiff ℝ ∞ (fun x => I * n * g x) := contDiff_const.mul hg
  have hiw : ContDiff ℝ ∞ (fun x => I * n * w x) := contDiff_const.mul hw
  have l₀ := lap_transform (n := n) (t := f (ray r) + 2 * (I * n) * g (ray r))
    hf (hif.sub hg) huθ hr (by
      rw [D_sub hif hg, D_mul hf]
      linear_combination I * (n : ℂ) * hu - hv + (n : ℂ)^2 * f (ray r) * I_sq) a
  have l₁ := lap_transform (n := n) (t := g (ray r) - 2 * (I * n) * f (ray r))
    hg (hig.add hf) hvθ hr (by
      rw [D_add hig hf, D_mul hg]
      linear_combination I * (n : ℂ) * hv + hu + (n : ℂ)^2 * g (ray r) * I_sq) a
  have l₂ := lap_transform (n := n) (t := 0) hw hiw hwθ hr (by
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
  simpa only [tr, profile, ray, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_sub,
    ofReal_pow, ofReal_one, ofReal_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    zero_mul, add_zero, zero_div, mul_assoc] using he

end Pipeflow.RegularCart
