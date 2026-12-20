/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistForcing

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex

theorem nontrivial_range {a : ℝ} (n : ℤ) (S : Vel → Vel) (P : Vel → DiscScalar)
    (hs : ∀ f, stokes DiscD (test (fun _ => 1)) 1 a f (S f) (P f))
    (unique : ∀ p q, stokes DiscD (test (fun _ => 1)) 1 0 0 0 p →
      stokes DiscD (test (fun _ => 1)) 1 0 0 0 q → p = q) :
    ∃ f ∈ sector n, S f ≠ 0 := by
  by_contra! hzero
  have flat (f : DiscScalar) (hf : axial f ∈ sector n) :
      DiscD False 0 f 0 ∧ DiscD False 1 f 0 := by
    have he := hs (axial f)
    rw [hzero _ hf] at he
    exact zero_response he
  obtain ⟨F, hF, hf, hn⟩ := angularPoly n
  let G (x : DiscPoint) := ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) * F x
  have hG : Continuous G := by unfold G; fun_prop
  have hg : ∀ t x, G (rotate t x) = chi n t * G x := by
    intro t x
    unfold G
    rw [rotRad, hf, mul_left_comm]
  let f := (onDisc hF).toLp F
  let g := (onDisc hG).toLp G
  have fd := flat f (axial_sector hF hf)
  have gd := flat g (axial_sector hG hg)
  let m := test (fun _ => 1)
  have nil (u : DiscScalar) (dx : DiscD False 0 u 0) (dy : DiscD False 1 u 0)
      (ht : m u = 0) : u = 0 :=
    unique _ _ (pressure_zero dx dy ht)
      (pressure_zero (weak_nil _ _) (weak_nil _ _) (test_zero _))
  have mf : m f ≠ 0 := by
    intro h
    have h₀ : F =ᵐ[discMeasure] (fun _ => 0) := by
      refine (onDisc hF).coeFn_toLp.symm.trans ?_
      rw [show (onDisc hF).toLp F = 0 from nil f fd.1 fd.2 h]
      exact Lp.coeFn_zero ℂ 2 discMeasure
    have e := Measure.eqOn_open_of_ae_eq h₀ discOpen hF.continuousOn continuousOn_const
    exact hn (1/2) (by norm_num) (e (by norm_num [unitDisc] : ![(1/2:ℝ), 0] ∈ unitDisc))
  have lin : m g • f + (-m f) • g = 0 := by
    apply nil
    · simpa using weak_add (weak_smul fd.1 (m g)) (weak_smul gd.1 (-m f))
    · simpa using weak_add (weak_smul fd.2 (m g)) (weak_smul gd.2 (-m f))
    · unfold m
      rw [test_add continuous_const, test_smul, test_smul]
      ring
  have pt : (fun x => m g * F x + (-m f) * G x) =ᵐ[discMeasure] (fun _ => 0) := by
    have hz := Lp.coeFn_add (m g • f) ((-m f) • g)
    rw [lin] at hz
    have hf' : ∀ᵐ x ∂discMeasure, f x = F x := (onDisc hF).coeFn_toLp
    have hg' : ∀ᵐ x ∂discMeasure, g x = G x := (onDisc hG).coeFn_toLp
    filter_upwards [hz, Lp.coeFn_smul (m g) f, Lp.coeFn_smul (-m f) g,
      Lp.coeFn_zero (μ := discMeasure) (E := ℂ) (p := 2), hf', hg'] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄, h₅, h₆] at h₁
    exact h₁.symm
  have e := Measure.eqOn_open_of_ae_eq pt discOpen
    (by fun_prop : Continuous (fun x => m g * F x + (-m f) * G x)).continuousOn
    continuousOn_const
  have val (r : ℝ) (hr : r ≠ 0) (hx : ![r, 0] ∈ unitDisc) : m g = m f * (r : ℂ)^2 := by
    have he := e hx
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, ofReal_pow] at he
    apply mul_right_cancel₀ (hn r hr)
    linear_combination he
  have h₁ := val (1/2) (by norm_num) (by norm_num [unitDisc])
  have h₂ := val (1/3) (by norm_num) (by norm_num [unitDisc])
  push_cast at h₁ h₂
  apply mf
  linear_combination (36 / 5 : ℂ) * (h₂ - h₁)

end Pipeflow.Modal
