/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistStokes
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex

/-- A polynomial of prescribed angular character, nonzero on the positive real ray. -/
theorem angularPoly (n : ℤ) :
    ∃ F : DiscPoint → ℂ, Continuous F ∧ (∀ t x, F (rotate t x) = chi n t * F x) ∧
      ∀ r : ℝ, r ≠ 0 → F ![r, 0] ≠ 0 := by
  obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, n = m ∨ n = -(m : ℤ) := by
    by_cases h : 0 ≤ n
    · exact ⟨n.toNat, Or.inl (Int.toNat_of_nonneg h).symm⟩
    · exact ⟨(-n).toNat, Or.inr (by omega)⟩
  · subst n
    let F (x : DiscPoint) := (x 0 : ℂ) + I * x 1
    refine ⟨fun x => F x ^ m, by unfold F; fun_prop, ?_, fun r hr =>
      pow_ne_zero m (by simpa [F] using hr)⟩
    intro t x
    have he : F (rotate t x) = exp (t * I) * F x := by
      simp [F, rotate, exp_ofReal_mul_I]
      linear_combination -((Complex.sin t : ℂ) * x 1) * I_sq
    dsimp only
    rw [he, mul_pow, chi, show I * (↑(↑m : ℤ) : ℂ) * t = m * (t * I) by push_cast; ring,
      exp_nat_mul]
  · subst n
    let F (x : DiscPoint) := (x 0 : ℂ) - I * x 1
    refine ⟨fun x => F x ^ m, by unfold F; fun_prop, ?_, fun r hr =>
      pow_ne_zero m (by simpa [F] using hr)⟩
    intro t x
    have he : F (rotate t x) = exp ((-t : ℝ) * I) * F x := by
      rw [exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp [F, rotate]
      linear_combination -((Complex.sin t : ℂ) * x 1) * I_sq
    dsimp only
    rw [he, mul_pow, chi,
      show I * (↑(-↑m : ℤ) : ℂ) * t = m * ((-t : ℝ) * I) by push_cast; ring, exp_nat_mul]

def axial (f : DiscScalar) : Vel := WithLp.toLp 2 ![0, 0, f]

theorem axial_sector {n : ℤ} {F : DiscPoint → ℂ} (hc : Continuous F)
    (ha : ∀ t x, F (rotate t x) = chi n t * F x) :
    axial ((onDisc hc).toLp F) ∈ sector n := by
  let f := (onDisc hc).toLp F
  apply mem_sector.mpr
  intro t
  ext i : 1
  fin_cases i
  · change C t • pull t 0 + D t • pull t 0 = chi n t • (0 : DiscScalar)
    simp
  · change C t • pull t 0 - D t • pull t 0 = chi n t • (0 : DiscScalar)
    simp
  · change pull t f = chi n t • f
    apply Lp.ext
    have he : ∀ᵐ x ∂discMeasure, f x = F x := (onDisc hc).coeFn_toLp
    filter_upwards [pull_ae t f, (rotMP t).quasiMeasurePreserving.ae he,
      Lp.coeFn_smul (chi n t) f, he] with x hx hy hz hw
    rw [hx, hy, ha, hz, Pi.smul_apply, smul_eq_mul, hw]

theorem weak_nil (wall : Prop) (i : Fin 2) : DiscD wall i 0 0 := by
  intro φ _ _ _
  exact (test_zero _).trans ((congrArg Neg.neg (test_zero _)).trans neg_zero).symm

theorem jet_nil {g h l} (hj : jet DiscD 0 g h l) : g = 0 ∧ h = 0 ∧ l = 0 := by
  obtain ⟨hg, hh, x, y, z, w, hx, _, _, hw, rfl⟩ := hj
  obtain rfl := weak_zero hg
  obtain rfl := weak_zero hh
  exact ⟨rfl, rfl, by rw [weak_zero hx, weak_zero hw, add_zero]⟩

theorem pressure_zero {p : DiscScalar} (hg : DiscD False 0 p 0) (hh : DiscD False 1 p 0)
    (hp : test (fun _ => 1) p = 0) :
    stokes DiscD (test (fun _ => 1)) 1 0 0 0 p := by
  refine ⟨0, 0, 0, 0, 0, fun i => ⟨weak_nil _ _, weak_nil _ _, 0, 0, 0, 0,
      weak_nil _ _, weak_nil _ _, weak_nil _ _, weak_nil _ _, (add_zero _).symm⟩,
    hg, hh, fun _ => hp, ?_, ?_, ?_, ?_⟩ <;> simp

theorem zero_response {a : ℝ} {f p : DiscScalar}
    (hs : stokes DiscD (test (fun _ => 1)) 1 a (axial f) 0 p) :
    DiscD False 0 f 0 ∧ DiscD False 1 f 0 := by
  obtain ⟨g, h, l, q, r, H, hq, hr, _, _, e₀, e₁, e₂⟩ := hs
  have h0 : q = 0 := by
    change (0 : DiscScalar) = _ at e₀
    simpa only [PiLp.zero_apply, smul_zero, (jet_nil (H 0)).2.2, sub_zero, zero_add]
      using e₀.symm
  have h1 : r = 0 := by
    change (0 : DiscScalar) = _ at e₁
    simpa only [PiLp.zero_apply, smul_zero, (jet_nil (H 1)).2.2, sub_zero, zero_add]
      using e₁.symm
  have h2 : f = (I * a) • p := by
    change f = _ at e₂
    simpa only [PiLp.zero_apply, smul_zero, (jet_nil (H 2)).2.2, sub_zero, zero_add] using e₂
  rw [h0] at hq
  rw [h1] at hr
  rw [h2]
  exact ⟨by simpa using weak_smul hq (I * a), by simpa using weak_smul hr (I * a)⟩

end Pipeflow.Modal
