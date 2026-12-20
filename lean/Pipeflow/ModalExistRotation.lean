/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex

abbrev Vel := PiLp 2 (fun _ : Fin 3 => DiscScalar)
abbrev C (t : ℝ) := (Real.cos t : ℂ)
abbrev D (t : ℝ) := (Real.sin t : ℂ)
def chi (n : ℤ) (t : ℝ) := exp (I * n * t)

theorem trig (t : ℝ) : C t ^ 2 + D t ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq t

theorem discOpen : IsOpen unitDisc :=
  isOpen_lt (by fun_prop : Continuous fun x : DiscPoint => x 0 ^ 2 + x 1 ^ 2) continuous_const

theorem rotRad (t : ℝ) (x : DiscPoint) :
    rotate t x 0 ^ 2 + rotate t x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq t

theorem rotMem (t : ℝ) (x : DiscPoint) : rotate t x ∈ unitDisc ↔ x ∈ unitDisc := by
  simp only [unitDisc, Set.mem_setOf, rotRad]

theorem rotNeg (t : ℝ) (x : DiscPoint) : rotate (-t) (rotate t x) = x := by
  ext i
  fin_cases i <;> simp [rotate]
  · linear_combination x 0 * Real.cos_sq_add_sin_sq t
  · linear_combination x 1 * Real.cos_sq_add_sin_sq t

def rotLin (t : ℝ) : DiscPoint →ₗ[ℝ] DiscPoint :=
  Matrix.toLin' !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem rotLin_apply (t : ℝ) (x : DiscPoint) : rotLin t x = rotate t x := by
  ext i
  fin_cases i <;> simp [rotLin, rotate, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem rotMP (t : ℝ) : MeasurePreserving (rotate t) discMeasure discMeasure := by
  have det : LinearMap.det (rotLin t) = 1 := by
    simp [rotLin, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have mp : MeasurePreserving (rotate t) volume volume := by
    rw [show rotate t = ⇑(rotLin t) from funext (rotLin_apply t) |>.symm]
    refine ⟨(rotLin t).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (det ▸ one_ne_zero : LinearMap.det (rotLin t) ≠ 0)]
    simp [det]
  have h := mp.restrict_preimage discOpen.measurableSet
  rw [show rotate t ⁻¹' unitDisc = unitDisc from Set.ext (rotMem t)] at h
  exact h

def pull (t : ℝ) : DiscScalar →L[ℂ] DiscScalar :=
  (Lp.compMeasurePreservingₗᵢ ℂ (rotate t) (rotMP t)).toContinuousLinearMap

theorem pull_ae (t : ℝ) (f : DiscScalar) :
    ∀ᵐ x ∂discMeasure, pull t f x = f (rotate t x) :=
  Lp.coeFn_compMeasurePreserving f (rotMP t)

def atComp (i : Fin 3) : Vel →L[ℂ] DiscScalar := PiLp.proj 2 _ i

def assemble (f g h : Vel →L[ℂ] DiscScalar) : Vel →L[ℂ] Vel :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => DiscScalar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![f,g,h])

/-- Rotate the arguments, and rotate the values of planar vectors back. -/
def act (t : ℝ) : Vel →L[ℂ] Vel :=
  let p i := (pull t).comp (atComp i)
  assemble (C t • p 0 + D t • p 1) (C t • p 1 - D t • p 0) (p 2)

theorem act_zero (t : ℝ) (u : Vel) :
    act t u 0 = C t • pull t (u 0) + D t • pull t (u 1) := rfl

theorem act_one (t : ℝ) (u : Vel) :
    act t u 1 = C t • pull t (u 1) - D t • pull t (u 0) := rfl

theorem act_two (t : ℝ) (u : Vel) : act t u 2 = pull t (u 2) := rfl

def sector (n : ℤ) : Submodule ℂ Vel :=
  ⨅ t : ℝ, (act t - chi n t • ContinuousLinearMap.id ℂ Vel).ker

theorem mem_sector {n : ℤ} {u : Vel} : u ∈ sector n ↔ ∀ t, act t u = chi n t • u := by
  simp [sector, Submodule.mem_iInf, sub_eq_zero]

theorem sectorClosed (n : ℤ) : IsClosed (sector n : Set Vel) := by
  rw [show (sector n : Set Vel) = ⋂ t : ℝ, {u | act t u = chi n t • u} by
    ext u
    simp [mem_sector]]
  exact isClosed_iInter fun t => isClosed_eq (act t).continuous (chi n t • ContinuousLinearMap.id ℂ Vel).continuous

theorem vel_pull {n : ℤ} {u : Vel} (hu : u ∈ sector n) (t : ℝ) :
    pull t (u 0) = chi n t • (C t • u 0 - D t • u 1) ∧
    pull t (u 1) = chi n t • (D t • u 0 + C t • u 1) ∧
    pull t (u 2) = chi n t • u 2 := by
  have hs := mem_sector.mp hu t
  have eq0 : pull t (u 0) = C t • act t u 0 - D t • act t u 1 := by
    rw [act_zero, act_one]
    match_scalars <;> first | ring1 | linear_combination -Complex.cos_sq_add_sin_sq (t : ℂ)
  have eq1 : pull t (u 1) = D t • act t u 0 + C t • act t u 1 := by
    rw [act_zero, act_one]
    match_scalars <;> first | ring1 | linear_combination -Complex.cos_sq_add_sin_sq (t : ℂ)
  rw [eq0, eq1, ← act_two t u, hs]
  simp only [PiLp.smul_apply]
  exact ⟨by module, by module, trivial⟩

theorem vel_ae {n : ℤ} {u : Vel} (hu : u ∈ sector n) (t : ℝ) :
    ∀ᵐ x ∂discMeasure,
      u 0 (rotate t x) = chi n t * (C t * u 0 x - D t * u 1 x) ∧
      u 1 (rotate t x) = chi n t * (D t * u 0 x + C t * u 1 x) ∧
      u 2 (rotate t x) = chi n t * u 2 x := by
  obtain ⟨h₀, h₁, h₂⟩ := vel_pull hu t
  have e₀ := pull_ae t (u 0)
  have e₁ := pull_ae t (u 1)
  have e₂ := pull_ae t (u 2)
  rw [h₀] at e₀
  rw [h₁] at e₁
  rw [h₂] at e₂
  filter_upwards [e₀, e₁, e₂, Lp.coeFn_smul (chi n t) (C t • u 0 - D t • u 1),
    Lp.coeFn_smul (chi n t) (D t • u 0 + C t • u 1), Lp.coeFn_smul (chi n t) (u 2),
    Lp.coeFn_sub (C t • u 0) (D t • u 1), Lp.coeFn_add (D t • u 0) (C t • u 1),
    Lp.coeFn_smul (C t) (u 0), Lp.coeFn_smul (C t) (u 1),
    Lp.coeFn_smul (D t) (u 0), Lp.coeFn_smul (D t) (u 1)] with x a b c d e f g h i j k l
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at d e f g h i j k l
  rw [← a, ← b, ← c, d, e, f, g, h, i, j, k, l]
  exact ⟨rfl, rfl, rfl⟩

theorem mode_of_sector {n : ℤ} {u : Vel} {p : DiscScalar}
    (hu : u ∈ sector n) (hp : ∀ t, pull t p = chi n t • p) : ModeType n u.ofLp p := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · filter_upwards [vel_ae hu t] with x h
    rw [h.1, h.2.1, show I * ((↑(n + 1 : ℤ)) : ℂ) * t = I * n * t + t * I by push_cast; ring,
      exp_add, exp_ofReal_mul_I]
    unfold chi C D
    linear_combination (exp (I * n * t) * Real.sin t * u 1 x) * (show I ^ 2 = -1 from I_sq).symm
  · filter_upwards [vel_ae hu t] with x h
    rw [h.1, h.2.1, show I * ((↑(n - 1 : ℤ)) : ℂ) * t = I * n * t + (-t : ℝ) * I by push_cast; ring,
      exp_add, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ofReal_neg]
    unfold chi C D
    linear_combination (exp (I * n * t) * Real.sin t * u 1 x) * (show I ^ 2 = -1 from I_sq).symm
  · exact (vel_ae hu t).mono fun x h => h.2.2
  · have he := pull_ae t p
    rw [hp] at he
    filter_upwards [he, Lp.coeFn_smul (chi n t) p] with x hx hy using hx.symm.trans hy

end Pipeflow.Modal
