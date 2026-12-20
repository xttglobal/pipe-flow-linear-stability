/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeJets
import Pipeflow.DecayJoinModes

/-! Pass the axial resolvent equation, including its pressure, through each angular projection. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Complex Modal Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma shear_comm (t : ℝ) (u : Vel) :
    pull t (shear u) = shear (act t u) := by
  apply Lp.ext
  filter_upwards [pull_ae t (shear u), (rotMP t).quasiMeasurePreserving.ae (shear_ae u),
    shear_ae (act t u), Lp.coeFn_add (C t • pull t (u 0)) (D t • pull t (u 1)),
    Lp.coeFn_sub (C t • pull t (u 1)) (D t • pull t (u 0)),
    Lp.coeFn_smul (C t) (pull t (u 0)), Lp.coeFn_smul (D t) (pull t (u 0)),
    Lp.coeFn_smul (C t) (pull t (u 1)), Lp.coeFn_smul (D t) (pull t (u 1)),
    pull_ae t (u 0), pull_ae t (u 1)] with x e f g h k h₀ k₀ h₁ k₁ a b
  rw [e, f, g, act_zero, act_one, h, k]
  simp only [Pi.add_apply, Pi.sub_apply, h₀, k₀, h₁, k₁, Pi.smul_apply, smul_eq_mul,
    a, b, rotate, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_sub, ofReal_add,
    ofReal_mul, C, D]
  ring

lemma force_comm (t R a : ℝ) (u : Vel) :
    act t (force R a u) = force R a (act t u) := by
  ext j : 1
  fin_cases j
  · change act t _ 0 = force R a _ 0
    rw [act_zero, force_zero, force_one, force_zero, act_zero]
    simp only [map_smul, map_add, base_comm]
    module
  · change act t _ 1 = force R a _ 1
    rw [act_one, force_zero, force_one, force_one, act_one]
    simp only [map_smul, map_sub, base_comm]
    module
  · change act t _ 2 = force R a _ 2
    rw [act_two, force_two, force_two, map_add, map_smul, map_smul, base_comm, shear_comm, act_two]

lemma project_force (n : ℤ) (R a : ℝ) (u : Vel) :
    project n (force R a u) = force R a (project n u) := by
  rw [project_apply, project_apply, map_coeff _ (orbit_cont u)]
  simp_rw [force_comm]

def projD (n : ℤ) (d : Fin 2 → Vel) (i : Fin 2) : Vel :=
  fourierCoeff (fun θ => rotD d (angle θ) i) n

def projDD (n : ℤ) (dd : Fin 2 → Fin 2 → Vel) (i k : Fin 2) : Vel :=
  fourierCoeff (fun θ => rotDD dd (angle θ) i k) n

lemma projDD_trace (n : ℤ) (dd : Fin 2 → Fin 2 → Vel) :
    projDD n dd 0 0 + projDD n dd 1 1 = project n (dd 0 0 + dd 1 1) := by
  rw [projDD, projDD, ← coeff_add (rotDD_cont dd 0 0) (rotDD_cont dd 1 1), project_apply]
  simp_rw [trace_rotDD]

lemma proj_div (n : ℤ) (d : Fin 2 → Vel) (u : Vel) (a : ℝ)
    (h : d 0 0 + d 1 1 + (I * a) • u 2 = 0) :
    projD n d 0 0 + projD n d 1 1 + (I * a) • project n u 2 = 0 := by
  have h₀ := comp_cont (rotD_cont d 0) 0
  have h₁ := comp_cont (rotD_cont d 1) 1
  have h₂ := comp_cont (orbit_cont u) 2
  rw [projD, projD, project_apply, comp_coeff (orbit_cont u), comp_coeff (rotD_cont d 0),
    comp_coeff (rotD_cont d 1), ← coeff_add h₀ h₁, ← coeff_smul,
    ← coeff_add (f := fun θ => rotD d (angle θ) 0 0 + rotD d (angle θ) 1 1)
      (g := fun θ => (I * a) • act (angle θ) u 2) (h₀.add h₁) ((continuous_const (y := I * a)).smul h₂)]
  simp_rw [fun t => div_rotD d u a t h]
  simp [fourierCoeff]

lemma proj_gradient (n : ℤ) {G : Vel} {p : DiscScalar} {a : ℝ}
    (hp : ∀ i : Fin 2, DiscD False i p (G i.castSucc)) (he : G 2 = (I * a) • p) :
    (∀ i : Fin 2, DiscD False i (fourierCoeff (fun θ => pull (angle θ) p) n)
      (project n G i.castSucc)) ∧
    project n G 2 = (I * a) • fourierCoeff (fun θ => pull (angle θ) p) n := by
  constructor
  · intro i
    rw [project_apply, comp_coeff (orbit_cont G)]
    apply coeff_weak (scalar_cont p) (comp_cont (orbit_cont G) _)
    intro θ
    fin_cases i
    · exact weak_pull_zero (hp 0) (hp 1) (angle θ)
    · exact weak_pull_one (hp 0) (hp 1) (angle θ)
  rw [project_apply, comp_coeff (orbit_cont G)]
  simp_rw [act_two, he, map_smul]
  exact coeff_smul _ _ _

lemma mode_of_balance {R a : ℝ} {n : ℤ} {z : ℂ} {u f G : Vel} {p : DiscScalar}
    {d : Fin 2 → Vel} {dd : Fin 2 → Fin 2 → Vel}
    (ht : ModeType n u.ofLp p) (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdd : ∀ i k j, DiscD False k (d i j) (dd i k j))
    (hp : ∀ i : Fin 2, DiscD False i p (G i.castSucc)) (he : G 2 = (I * a) • p)
    (hv : d 0 0 + d 1 1 + (I * a) • u 2 = 0)
    (hb : z • u - f + G = (R : ℂ)⁻¹ • (dd 0 0 + dd 1 1 - (a : ℂ)^2 • u) + force 1 a u) :
    ForcedMode R a n z u.ofLp f.ofLp := by
  refine ⟨p, fun i => (d i).ofLp, fun i k => (dd i k).ofLp, fun i => G i.castSucc,
    ht, hd, hdd, hp, ?_⟩
  apply Filter.Eventually.and
  · filter_upwards [Lp.coeFn_add (d 0 0) (d 1 1), Lp.coeFn_smul (I * a) (u 2),
      Lp.coeFn_add (d 0 0 + d 1 1) ((I * a) • u 2), Lp.coeFn_zero ℂ 2 discMeasure]
      with x e f g h
    rw [hv] at g
    rw [h, Pi.add_apply, e, f] at g
    exact g.symm
  apply ae_all_iff.mpr
  intro j
  have hG : ∀ᵐ x ∂discMeasure, G j x = ![G 0 x, G 1 x, I * a * p x] j := by
    fin_cases j
    · exact Filter.Eventually.of_forall fun _ => rfl
    · exact Filter.Eventually.of_forall fun _ => rfl
    · change ∀ᵐ x ∂discMeasure, G 2 x = _
      rw [he]
      exact Lp.coeFn_smul (I * a) p
  have h := congrArg (fun v : Vel => v j) hb
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] at h
  let l := dd 0 0 j + dd 1 1 j - (a : ℂ)^2 • u j
  filter_upwards [hG, force_ae 1 a u j, Lp.coeFn_add (z • u j - f j) (G j),
    Lp.coeFn_sub (z • u j) (f j), Lp.coeFn_smul z (u j),
    Lp.coeFn_add ((R : ℂ)⁻¹ • l) (force 1 a u j), Lp.coeFn_smul (R : ℂ)⁻¹ l,
    Lp.coeFn_sub (dd 0 0 j + dd 1 1 j) ((a : ℂ)^2 • u j),
    Lp.coeFn_add (dd 0 0 j) (dd 1 1 j), Lp.coeFn_smul ((a : ℂ)^2) (u j)]
    with x e b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hx := congrArg (fun v : DiscScalar => v x) h
  dsimp only [l] at h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, e, b, ofReal_one, mul_one] at hx
  change (z + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)) * u j x -
    (if j = 2 then 2 * ((x 0 : ℂ)*u 0 x + (x 1 : ℂ)*u 1 x) else 0) +
    ![G 0 x, G 1 x, I * a * p x] j =
    (dd 0 0 j x + dd 1 1 j x - (a : ℂ)^2 * u j x) / R + f j x
  rw [div_eq_mul_inv]
  linear_combination hx

lemma angular_modes (R a : ℝ) (n : ℤ) (z : ℂ) (u f G : Vel) (p : DiscScalar)
    (d : Fin 2 → Vel) (dd : Fin 2 → Fin 2 → Vel)
    (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdd : ∀ i k j, DiscD False k (d i j) (dd i k j))
    (hp : ∀ i : Fin 2, DiscD False i p (G i.castSucc)) (he : G 2 = (I * a) • p)
    (hv : d 0 0 + d 1 1 + (I * a) • u 2 = 0)
    (hb : z • u - f + G = (R : ℂ)⁻¹ • (dd 0 0 + dd 1 1 - (a : ℂ)^2 • u) + force 1 a u) :
    ForcedMode R a n z (project n u).ofLp (project n f).ofLp := by
  have hG := proj_gradient n hp he
  refine mode_of_balance (d := projD n d) (dd := projDD n dd) (project_type n u p)
    ?_ ?_ hG.1 hG.2 (proj_div n d u a hv) ?_
  · intro i j
    rw [project_apply, projD, comp_coeff (orbit_cont u), comp_coeff (rotD_cont d i)]
    exact coeff_weak (comp_cont (orbit_cont u) _) (comp_cont (rotD_cont d i) _)
      (fun θ => weak_rotD hd (angle θ) i j) n
  · intro i k j
    rw [projD, projDD, comp_coeff (rotD_cont d i), comp_coeff (rotDD_cont dd i k)]
    exact coeff_weak (comp_cont (rotD_cont d i) _) (comp_cont (rotDD_cont dd i k) _)
      (fun θ => weak_rotDD hdd (angle θ) i k j) n
  · rw [projDD_trace]
    have h := congrArg (project n) hb
    simpa only [map_add, map_sub, map_smul, project_force] using h

end Pipeflow.FourierPipe
