/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphPrincipal
import Pipeflow.ModalGraphRellich
import Pipeflow.ModalExistForce

/-! # The bounded lower order terms -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set Complex Modal

def toVel : DiscVector ≃L[ℂ] Vel :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => DiscScalar)).symm

lemma rotated {n : ℤ} {u : DiscVector} {p : DiscScalar} (h : ModeType n u p) (t : ℝ) :
    ∀ᵐ x ∂discMeasure,
      u 0 (rotate t x) = chi n t * (C t * u 0 x - D t * u 1 x) ∧
      u 1 (rotate t x) = chi n t * (D t * u 0 x + C t * u 1 x) := by
  filter_upwards [h.1 t, h.2.1 t] with x hp hm
  rw [show I * ((↑(n + 1 : ℤ)) : ℂ) * t = I * n * t + t * I by push_cast; ring,
    exp_add, exp_ofReal_mul_I] at hp
  rw [show I * ((↑(n - 1 : ℤ)) : ℂ) * t = I * n * t + (-t : ℝ) * I by push_cast; ring,
    exp_add, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ofReal_neg] at hm
  unfold chi C D
  constructor
  · linear_combination hp / 2 + hm / 2 + (exp (I * n * t) * Real.sin t * u 1 x) * I_sq
  · apply mul_left_cancel₀ I_ne_zero
    linear_combination hp / 2 - hm / 2

lemma in_sector {n : ℤ} {u : DiscVector} {p : DiscScalar} (h : ModeType n u p) :
    toVel u ∈ sector n := by
  apply mem_sector.mpr
  intro t
  have a : C t • pull t (u 0) + D t • pull t (u 1) = chi n t • u 0 := by
    apply Lp.ext
    filter_upwards [rotated h t, pull_ae t (u 0), pull_ae t (u 1),
      Lp.coeFn_add (C t • pull t (u 0)) (D t • pull t (u 1)),
      Lp.coeFn_smul (C t) (pull t (u 0)), Lp.coeFn_smul (D t) (pull t (u 1)),
      Lp.coeFn_smul (chi n t) (u 0)] with x hr h0 h1 he hc hd hk
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he hc hd hk
    rw [he, hc, hd, hk, h0, h1, hr.1, hr.2]
    linear_combination (chi n t * u 0 x) * trig t
  have b : C t • pull t (u 1) - D t • pull t (u 0) = chi n t • u 1 := by
    apply Lp.ext
    filter_upwards [rotated h t, pull_ae t (u 0), pull_ae t (u 1),
      Lp.coeFn_sub (C t • pull t (u 1)) (D t • pull t (u 0)),
      Lp.coeFn_smul (C t) (pull t (u 1)), Lp.coeFn_smul (D t) (pull t (u 0)),
      Lp.coeFn_smul (chi n t) (u 1)] with x hr h0 h1 he hc hd hk
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at he hc hd hk
    rw [he, hc, hd, hk, h0, h1, hr.1, hr.2]
    linear_combination (chi n t * u 1 x) * trig t
  ext i : 1
  fin_cases i
  · exact a
  · exact b
  · exact mem_angular.mp (mode_iff.mp h).2.2.1 t

def forcing (R a : ℝ) : DiscVector →L[ℂ] DiscVector :=
  toVel.symm.toContinuousLinearMap.comp ((force R a).comp toVel.toContinuousLinearMap)

lemma forcing_mode {n : ℤ} {u : DiscVector} {p : DiscScalar} (h : ModeType n u p) (R a : ℝ) :
    ModeType n (forcing R a u) 0 :=
  mode_of_sector (force_sector R a n _ (in_sector h)) (fun _ => by simp)

lemma forcing_ae (R a : ℝ) (u : DiscVector) (i : Fin 3) : ∀ᵐ x ∂discMeasure,
    forcing R a u i x = (-(R : ℂ) * I * a) * ((1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2) * u i x) +
      (if i = 2 then 2 * R * ((x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x) else 0) :=
  force_ae R a (toVel u) i

lemma force_poly (R a : ℝ) : forcing R a = (R : ℂ) • forcing 1 0 +
    ((R : ℂ) * a) • (forcing 1 1 - forcing 1 0) := by
  have h : force R a = (R : ℂ) • force 1 0 + ((R : ℂ) * a) • (force 1 1 - force 1 0) := by
    ext u i : 2
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    fin_cases i <;> simp [force_zero, force_one, force_two] <;> module
  ext u : 1
  simp only [forcing, h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_add, map_sub, map_smul]

def axial : DiscScalar →L[ℂ] DiscVector :=
  ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.id ℂ DiscScalar]

lemma axial_mode {n : ℤ} {q p : DiscScalar} (h : p ∈ angular n) (k : q ∈ angular n) :
    ModeType n (axial p) q := by
  rw [mode_iff]
  change (0 : DiscScalar) + I • 0 ∈ angular (n+1) ∧
    (0 : DiscScalar) - I • 0 ∈ angular (n-1) ∧ p ∈ angular n ∧ q ∈ angular n
  simp [h,k]

def mass : Data →L[ℂ] Data :=
  (ContinuousLinearMap.fst ℂ DiscVector (DiscScalar × Grad)).prod 0

def body (R a : ℝ) : Data →L[ℂ] Data :=
  ((forcing R a).comp (ContinuousLinearMap.fst ℂ DiscVector (DiscScalar × Grad))).prod 0

def mixed : Data →L[ℂ] Data where
  toFun y := (axial y.2.1, y.1 2, y.2.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk]
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    RingHom.id_apply, map_smul, Prod.smul_mk]
  cont := by fun_prop

def gauge (n : ℤ) : Data →L[ℂ] Data where
  toFun y := (0, correction n y.2.1, 0)
  map_add' x y := by simp
  map_smul' c x := by simp
  cont := by fun_prop

def constantTerm (n : ℤ) (R a : ℝ) : Data →L[ℂ] Data :=
  body R a + (-((a : ℂ)^2)) • mass + (-(I * a)) • mixed + gauge n

def linearTerm (R : ℝ) : Data →L[ℂ] Data := (-(R : ℂ)) • mass

lemma body_cont : Continuous fun q : ℝ × ℝ => body q.1 q.2 := by
  have h (R a : ℝ) : body R a = (R : ℂ) • body 1 0 +
      ((R : ℂ) * a) • (body 1 1 - body 1 0) := by
    apply ContinuousLinearMap.ext
    intro x
    change (forcing R a x.1, (0 : DiscScalar × Grad)) = (R : ℂ) • (forcing 1 0 x.1, 0) +
      ((R : ℂ) * a) • ((forcing 1 1 x.1, 0) - (forcing 1 0 x.1, 0))
    rw [force_poly]
    simp
  rw [show (fun q : ℝ × ℝ => body q.1 q.2) = (fun q => (q.1 : ℂ) • body 1 0 +
    ((q.1 : ℂ) * q.2) • (body 1 1 - body 1 0)) from funext fun q => h q.1 q.2]
  fun_prop

lemma constant_cont (n : ℤ) : Continuous fun p : ℝ × ℝ => constantTerm n p.1 p.2 :=
  ((body_cont.add (by fun_prop)).add (by fun_prop)).add continuous_const

lemma linear_cont : Continuous fun p : ℝ × ℝ => linearTerm p.1 := by
  unfold linearTerm
  fun_prop

lemma mass_mem {n : ℤ} (x : domain n) : mass (low n x) ∈ target n := by
  refine ⟨?_, fun i => weak_zero⟩
  change ModeType n (vel x) 0
  simpa using mode_pressure 0 x.property.1

lemma constant_mem {n : ℤ} (R a : ℝ) (x : domain n) : constantTerm n R a (low n x) ∈ target n := by
  have hb : body R a (low n x) ∈ target n :=
    ⟨forcing_mode x.property.1 R a, fun _ => weak_zero⟩
  have hm := mode_iff.mp x.property.1
  have hq : mixed (low n x) ∈ target n :=
    ⟨axial_mode hm.2.2.2 hm.2.2.1, fun i => weak_interior (x.property.2.1 i 2)⟩
  have hg : gauge n (low n x) ∈ target n := by
    refine ⟨?_, fun i => corr_weak n (prs x) i⟩
    change ModeType n 0 (correction n (prs x))
    simp [mode_iff, corr_mode]
  exact (target n).add_mem ((target n).add_mem ((target n).add_mem hb
    ((target n).smul_mem _ (mass_mem x))) ((target n).smul_mem _ hq)) hg

lemma linear_mem {n : ℤ} (R : ℝ) (x : domain n) : linearTerm R (low n x) ∈ target n :=
  (target n).smul_mem _ (mass_mem x)

end Pipeflow.Graph

