/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistRotation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex
open scoped ENNReal

theorem xy_bound {x : DiscPoint} (hx : x ∈ unitDisc) (i : Fin 2) : |x i| ≤ 1 := by
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  rw [abs_le]
  fin_cases i <;> constructor <;> norm_num <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem coord_bdd (i : Fin 2) : MemLp (fun x : DiscPoint => (x i : ℂ)) ∞ discMeasure := by
  apply memLp_top_of_bound (by fun_prop : Continuous fun x : DiscPoint => (x i : ℂ)).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem discOpen.measurableSet] with x hx
  simpa only [Complex.norm_real, Real.norm_eq_abs] using xy_bound hx i

def coord (i : Fin 2) : DiscScalar →L[ℂ] DiscScalar :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL discMeasure ∞ 2 2 ((coord_bdd i).toLp _)

theorem coord_ae (i : Fin 2) (f : DiscScalar) :
    ∀ᵐ x ∂discMeasure, coord i f x = x i * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((coord_bdd i).toLp _) f,
    (coord_bdd i).coeFn_toLp] with x hx he
  exact hx.trans (congrArg (fun a : ℂ => a * f x) he)

def base : DiscScalar →L[ℂ] DiscScalar :=
  ContinuousLinearMap.id ℂ DiscScalar - (coord 0).comp (coord 0) - (coord 1).comp (coord 1)

theorem base_ae (f : DiscScalar) : ∀ᵐ x ∂discMeasure,
    base f x = (1 - (x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2) * f x := by
  change ∀ᵐ x ∂discMeasure, (f - coord 0 (coord 0 f) - coord 1 (coord 1 f) : DiscScalar) x = _
  filter_upwards [Lp.coeFn_sub (f - coord 0 (coord 0 f)) (coord 1 (coord 1 f)),
    Lp.coeFn_sub f (coord 0 (coord 0 f)), coord_ae 0 (coord 0 f), coord_ae 1 (coord 1 f),
    coord_ae 0 f, coord_ae 1 f] with x a b c d e g
  simp only [Pi.sub_apply] at a b
  rw [a, b, c, d, e, g]
  ring

theorem base_comm (t : ℝ) (f : DiscScalar) : pull t (base f) = base (pull t f) := by
  apply Lp.ext
  filter_upwards [pull_ae t (base f), (rotMP t).quasiMeasurePreserving.ae (base_ae f),
    base_ae (pull t f), pull_ae t f] with x h₁ h₂ h₃ h₄
  have r : (rotate t x 0 : ℂ)^2 + (rotate t x 1 : ℂ)^2 = (x 0 : ℂ)^2 + (x 1 : ℂ)^2 := by
    exact_mod_cast rotRad t x
  rw [h₁, h₂, h₃, h₄, sub_sub, r, ← sub_sub]

def shear : Vel →L[ℂ] DiscScalar :=
  (coord 0).comp (atComp 0) + (coord 1).comp (atComp 1)

theorem shear_apply (u : Vel) : shear u = coord 0 (u 0) + coord 1 (u 1) := rfl

theorem shear_ae (u : Vel) : ∀ᵐ x ∂discMeasure,
    shear u x = (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x := by
  rw [shear_apply]
  filter_upwards [Lp.coeFn_add (coord 0 (u 0)) (coord 1 (u 1)), coord_ae 0 (u 0),
    coord_ae 1 (u 1)] with x h h₀ h₁
  exact h.trans (congrArg₂ (· + ·) h₀ h₁)

theorem shear_sector {n : ℤ} {u : Vel} (hu : u ∈ sector n) (t : ℝ) :
    pull t (shear u) = chi n t • shear u := by
  apply Lp.ext
  filter_upwards [pull_ae t (shear u), (rotMP t).quasiMeasurePreserving.ae (shear_ae u),
    vel_ae hu t, Lp.coeFn_smul (chi n t) (shear u), shear_ae u] with x e f g h k
  rw [e, f, g.1, g.2.1, h, Pi.smul_apply, smul_eq_mul, k]
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_sub, ofReal_add, ofReal_mul]
  linear_combination (chi n t * ((x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x)) * trig t

/-- Lower order terms on the right of the shifted Stokes equation. -/
def force (R a : ℝ) : Vel →L[ℂ] Vel :=
  let b i := (-(R : ℂ) * I * a) • base.comp (atComp i)
  assemble (b 0) (b 1) (b 2 + (2 * (R : ℂ)) • shear)

theorem force_zero (R a : ℝ) (u : Vel) :
    force R a u 0 = (-(R : ℂ) * I * a) • base (u 0) := rfl

theorem force_one (R a : ℝ) (u : Vel) :
    force R a u 1 = (-(R : ℂ) * I * a) • base (u 1) := rfl

theorem force_two (R a : ℝ) (u : Vel) :
    force R a u 2 = (-(R : ℂ) * I * a) • base (u 2) + (2 * (R : ℂ)) • shear u := rfl

theorem force_sector (R a : ℝ) (n : ℤ) (u : Vel) (hu : u ∈ sector n) :
    force R a u ∈ sector n := by
  apply mem_sector.mpr
  intro t
  have eq0 : C t • pull t (u 0) + D t • pull t (u 1) = chi n t • u 0 :=
    congrArg (fun v : Vel => v 0) (mem_sector.mp hu t)
  have eq1 : C t • pull t (u 1) - D t • pull t (u 0) = chi n t • u 1 :=
    congrArg (fun v : Vel => v 1) (mem_sector.mp hu t)
  ext i : 1
  fin_cases i
  · change act t _ 0 = chi n t • force R a u 0
    rw [act_zero, force_zero, force_one, map_smul, map_smul, base_comm, base_comm]
    calc
      _ = (-(R : ℂ) * I * a) • base (C t • pull t (u 0) + D t • pull t (u 1)) := by
        rw [map_add, map_smul, map_smul]
        module
      _ = _ := by rw [eq0, map_smul]; module
  · change act t _ 1 = chi n t • force R a u 1
    rw [act_one, force_one, force_zero, map_smul, map_smul, base_comm, base_comm]
    calc
      _ = (-(R : ℂ) * I * a) • base (C t • pull t (u 1) - D t • pull t (u 0)) := by
        rw [map_sub, map_smul, map_smul]
        module
      _ = _ := by rw [eq1, map_smul]; module
  · change act t _ 2 = chi n t • force R a u 2
    rw [act_two, force_two, map_add, map_smul, map_smul, base_comm,
      (vel_pull hu t).2.2, map_smul, shear_sector hu]
    module

theorem force_ae (R a : ℝ) (u : Vel) (i : Fin 3) : ∀ᵐ x ∂discMeasure,
    force R a u i x = (-(R : ℂ) * I * a) * ((1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2) * u i x) +
      (if i = 2 then 2 * R * ((x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x) else 0) := by
  let k := -(R : ℂ) * I * a
  filter_upwards [Lp.coeFn_smul k (base (u i)), base_ae (u i),
    Lp.coeFn_add (k • base (u 2)) ((2 * (R : ℂ)) • shear u),
    Lp.coeFn_smul (2 * (R : ℂ)) (shear u), shear_ae u] with x e f g h l
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at e g h
  rw [f] at e
  rw [h, l] at g
  by_cases hi : i = 2
  · subst i
    rw [force_two, g, e, if_pos rfl]
  · have hforce : force R a u i = k • base (u i) := by
      fin_cases i
      · rfl
      · rfl
      · exact (hi rfl).elim
    rw [hforce, if_neg hi, add_zero]
    exact e

end Pipeflow.Modal
