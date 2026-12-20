/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeCircle

/-! Rotate both the derivative indices and the velocity indices before taking coefficients. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Complex Modal Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma coeff_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : Angle → E} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fourierCoeff (fun θ => f θ + g θ) n = fourierCoeff f n + fourierCoeff g n := by
  simp only [fourierCoeff, smul_add]
  exact integral_add (weighted hf n) (weighted hg n)

lemma coeff_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : ℂ) (f : Angle → E) (n : ℤ) :
    fourierCoeff (fun θ => c • f θ) n = c • fourierCoeff f n := by
  simp only [fourierCoeff, smul_comm (fourier (-n) _) c]
  exact integral_smul c _

lemma coeff_weak {w : Prop} {i : Fin 2} {f g : Angle → DiscScalar}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ θ, DiscD w i (f θ) (g θ)) (n : ℤ) :
    DiscD w i (fourierCoeff f n) (fourierCoeff g n) := by
  rw [Graph.weak_iff]
  intro φ hd k hw
  rw [map_coeff _ hg, map_coeff _ hf]
  simp_rw [fun θ => Graph.weak_iff.mp (h θ) φ hd k hw]
  simp [fourierCoeff, integral_neg]

lemma comp_coeff {v : Angle → Vel} (hv : Continuous v) (n : ℤ) (j : Fin 3) :
    (fourierCoeff v n) j = fourierCoeff (fun θ => v θ j) n :=
  map_coeff (atComp j) hv n

lemma comp_cont {v : Angle → Vel} (hv : Continuous v) (j : Fin 3) :
    Continuous (fun θ => v θ j) := (atComp j).continuous.comp hv

def rotateIndex (d : Fin 2 → Vel) (t : ℝ) (i : Fin 2) : Vel :=
  ![C t • d 0 + D t • d 1, C t • d 1 - D t • d 0] i

def rotD (d : Fin 2 → Vel) (t : ℝ) := rotateIndex (fun k => act t (d k)) t

def rotDD (dd : Fin 2 → Fin 2 → Vel) (t : ℝ) (i k : Fin 2) :=
  rotateIndex (fun j => rotD (dd j) t k) t i

lemma rotateIndex_cont {d : Angle → Fin 2 → Vel} (h : ∀ i, Continuous (fun θ => d θ i))
    (i : Fin 2) : Continuous (fun θ => rotateIndex (d θ) (angle θ) i) := by
  have hc : Continuous (fun θ : Angle => C (angle θ)) :=
    continuous_angle (f := C) (fun t => by simp [C]) (by unfold C; fun_prop)
  have hs : Continuous (fun θ : Angle => D (angle θ)) :=
    continuous_angle (f := D) (fun t => by simp [D]) (by unfold D; fun_prop)
  fin_cases i
  · exact (hc.smul (h 0)).add (hs.smul (h 1))
  · exact (hc.smul (h 1)).sub (hs.smul (h 0))

lemma rotD_cont (d : Fin 2 → Vel) (i : Fin 2) :
    Continuous (fun θ : Angle => rotD d (angle θ) i) :=
  rotateIndex_cont (d := fun θ j => act (angle θ) (d j)) (fun j => orbit_cont (d j)) i

lemma rotDD_cont (dd : Fin 2 → Fin 2 → Vel) (i k : Fin 2) :
    Continuous (fun θ : Angle => rotDD dd (angle θ) i k) :=
  rotateIndex_cont (d := fun θ j => rotD (dd j) (angle θ) k)
    (fun j => rotD_cont (dd j) k) i

lemma weak_rotD {w : Prop} {u : Vel} {d : Fin 2 → Vel}
    (hd : ∀ i j, DiscD w i (u j) (d i j)) (t : ℝ) :
    ∀ i j, DiscD w i (act t u j) (rotD d t i j) := by
  have h₀ (j) := weak_pull_zero (hd 0 j) (hd 1 j) t
  have h₁ (j) := weak_pull_one (hd 0 j) (hd 1 j) t
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotD, rotateIndex, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, act_zero, act_one, Fin.zero_eta, Fin.mk_one]
  · convert weak_add (weak_smul (h₀ 0) (C t)) (weak_smul (h₀ 1) (D t)) using 1; module
  · convert weak_sub (weak_smul (h₀ 1) (C t)) (weak_smul (h₀ 0) (D t)) using 1; module
  · exact h₀ 2
  · convert weak_add (weak_smul (h₁ 0) (C t)) (weak_smul (h₁ 1) (D t)) using 1; module
  · convert weak_sub (weak_smul (h₁ 1) (C t)) (weak_smul (h₁ 0) (D t)) using 1; module
  · exact h₁ 2

lemma weak_rotDD {d : Fin 2 → Vel} {dd : Fin 2 → Fin 2 → Vel}
    (hd : ∀ i k j, DiscD False k (d i j) (dd i k j)) (t : ℝ) :
    ∀ i k j, DiscD False k (rotD d t i j) (rotDD dd t i k j) := by
  intro i k j
  have H (l) := weak_rotD (hd l) t k j
  fin_cases i
  · exact weak_add (weak_smul (H 0) (C t)) (weak_smul (H 1) (D t))
  · exact weak_sub (weak_smul (H 1) (C t)) (weak_smul (H 0) (D t))

lemma trace_rotDD (dd : Fin 2 → Fin 2 → Vel) (t : ℝ) :
    rotDD dd t 0 0 + rotDD dd t 1 1 = act t (dd 0 0 + dd 1 1) := by
  simp only [rotDD, rotD, rotateIndex, Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
  match_scalars <;> first | ring1 | linear_combination Complex.cos_sq_add_sin_sq (t : ℂ)

lemma div_rotD (d : Fin 2 → Vel) (u : Vel) (a t : ℝ)
    (h : d 0 0 + d 1 1 + (I * a) • u 2 = 0) :
    rotD d t 0 0 + rotD d t 1 1 + (I * a) • act t u 2 = 0 := by
  have hz : pull t (d 0 0 + d 1 1 + (I * a) • u 2) = 0 := by rw [h, map_zero]
  refine Eq.trans ?_ hz
  simp only [rotD, rotateIndex, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, act_zero, act_one, act_two, map_add, map_smul]
  match_scalars <;> first | ring1 | linear_combination Complex.cos_sq_add_sin_sq (t : ℂ)

end Pipeflow.FourierPipe
