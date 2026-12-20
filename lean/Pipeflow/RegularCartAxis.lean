/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The power of the radius in a smooth angular coefficient -/

noncomputable section
namespace Pipeflow.RegularCart

open Set Complex Filter
open scoped ContDiff Topology

variable {f : DiscPoint → ℂ} {j : ℤ}

private theorem along (hf : ContDiff ℝ ∞ f) (x v : DiscPoint) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact ((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd (by simp)

private theorem rotate_D (hf : ContDiff ℝ ∞ f)
    (h : ∀ a, ∀ x ∈ unitDisc, f (rotate a x) = exp (I * j * a) * f x)
    (a : ℝ) {x : DiscPoint} (hx : x ∈ unitDisc) (v : DiscPoint) :
    fderiv ℝ f (rotate a x) (rotate a v) = exp (I * j * a) * fderiv ℝ f x v := by
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hm : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ unitDisc :=
    hc.continuousAt (disc_open.mem_nhds (by simpa using hx))
  have he : (fun t : ℝ => f (rotate a x + t • rotate a v)) =ᶠ[𝓝 0]
      fun t : ℝ => exp (I * j * a) * f (x + t • v) := by
    filter_upwards [hm] with t ht
    rw [← h a _ ht]
    congr 1
    ext i
    fin_cases i <;> simp [rotate] <;> ring
  exact (along hf (rotate a x) (rotate a v)).unique (((along hf x v).const_mul (exp (I * j * a))).congr_of_eventuallyEq he)

private theorem shifted_D (hf : ContDiff ℝ ∞ f)
    (h : ∀ a, ∀ x ∈ unitDisc, f (rotate a x) = exp (I * j * a) * f x) :
    (∀ a, ∀ x ∈ unitDisc, D 0 f (rotate a x) + I * D 1 f (rotate a x) =
      exp (I * (↑(j + 1 : ℤ) : ℂ) * a) * (D 0 f x + I * D 1 f x)) ∧
    (∀ a, ∀ x ∈ unitDisc, D 0 f (rotate a x) - I * D 1 f (rotate a x) =
      exp (I * (↑(j - 1 : ℤ) : ℂ) * a) * (D 0 f x - I * D 1 f x)) := by
  have pair (a : ℝ) (x : DiscPoint) (hx : x ∈ unitDisc) :
      (Real.cos a : ℂ) * D 0 f (rotate a x) + (Real.sin a : ℂ) * D 1 f (rotate a x) =
        exp (I * j * a) * D 0 f x ∧
      (Real.cos a : ℂ) * D 1 f (rotate a x) - (Real.sin a : ℂ) * D 0 f (rotate a x) =
        exp (I * j * a) * D 1 f x := by
    have h₀ := rotate_D hf h a hx (Pi.single 0 1)
    have h₁ := rotate_D hf h a hx (Pi.single 1 1)
    rw [show rotate a (Pi.single 0 1) =
      Real.cos a • (Pi.single (0 : Fin 2) (1 : ℝ)) + Real.sin a • Pi.single 1 1 by
        ext i; fin_cases i <;> simp [rotate]] at h₀
    rw [show rotate a (Pi.single 1 1) =
      Real.cos a • (Pi.single (1 : Fin 2) (1 : ℝ)) - Real.sin a • Pi.single 0 1 by
        ext i; fin_cases i <;> simp [rotate]] at h₁
    simpa only [D, map_add, map_sub, map_smul, real_smul] using And.intro h₀ h₁
  constructor
  · intro a x hx
    obtain ⟨h₀, h₁⟩ := pair a x hx
    apply mul_left_cancel₀ (exp_ne_zero (-(a : ℂ) * I))
    rw [← mul_assoc _ (exp _), ← exp_add, Int.cast_add, Int.cast_one,
      show -(a : ℂ) * I + I * (j + 1 : ℂ) * a = I * j * a by ring,
      exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
    linear_combination h₀ + I * h₁ - (Real.sin a : ℂ) * D 1 f (rotate a x) * I_sq
  · intro a x hx
    obtain ⟨h₀, h₁⟩ := pair a x hx
    apply mul_left_cancel₀ (exp_ne_zero ((a : ℂ) * I))
    rw [← mul_assoc _ (exp _), ← exp_add, Int.cast_sub, Int.cast_one,
      show (a : ℂ) * I + I * (j - 1 : ℂ) * a = I * j * a by ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    linear_combination h₀ - I * h₁ - (Real.sin a : ℂ) * D 1 f (rotate a x) * I_sq

/-- Each application of the generator on the radius extracts one factor of
the radius. Both derivative characters have order at least one less. -/
private theorem factor (k : ℕ) (hk : k ≤ j.natAbs) (hf : ContDiff ℝ ∞ f)
    (h : ∀ a, ∀ x ∈ unitDisc, f (rotate a x) = exp (I * j * a) * f x) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1, tr f r = (r : ℂ)^k * g r := by
  induction k generalizing j f with
  | zero => exact ⟨tr f, smooth_tr hf, fun r _ => by simp⟩
  | succ k ih =>
    have hj : j ≠ 0 := by omega
    have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    have hi : ContDiff ℝ ∞ (fun x => I * D 1 f x) := contDiff_const.mul (smooth_D hf 1)
    obtain ⟨hpos, hneg⟩ := shifted_D hf h
    obtain ⟨g, hg, eg⟩ := ih (j := j+1) (by omega) ((smooth_D hf 0).add hi) hpos
    obtain ⟨q, hq, eq⟩ := ih (j := j-1) (by omega) ((smooth_D hf 0).sub hi) hneg
    refine ⟨fun r => (g r - q r) / (2 * I * (I * j)), (hg.sub hq).div_const _, ?_⟩
    intro r hr
    have hs := spin_eigen hf h (ray_mem hr)
    rw [spin_ray] at hs
    have e := eg r hr
    have d := eq r hr
    simp only [tr] at e d ⊢
    have hden := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (mul_ne_zero I_ne_zero hj')
    rw [← mul_div_assoc, eq_div_iff hden, pow_succ]
    linear_combination (r : ℂ) * e - (r : ℂ) * d - 2 * I * hs

private theorem half_turn (j : ℤ) :
    exp (I * j * Real.pi) = (-1 : ℂ)^j.natAbs := by
  rw [show I * j * Real.pi = (j : ℂ) * (Real.pi * I) by ring, exp_int_mul,
    exp_pi_mul_I, ← zpow_natCast, Int.natCast_natAbs]
  rcases le_total 0 j with hj | hj
  · rw [abs_of_nonneg hj]
  · rw [abs_of_nonpos hj, zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The input is M. Golubitsky and V. Guillemin, *Stable Mappings and Their Singularities*,
  Chapter IV, §3, Example (A), p. 108 (Whitney’s theorem). -/
theorem axis_regular
    (whitney : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → Function.Even F →
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ t, F t = G (t ^ 2))
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ a, ∀ x ∈ unitDisc, f (rotate a x) = exp (I * j * a) * f x) :
    AxisRegular j (tr f) := by
  obtain ⟨g, hg, eg⟩ := factor j.natAbs le_rfl hf h
  let F := fun r => (g r + g (-r)) / 2
  have hF : ContDiff ℝ ∞ F := (hg.add (hg.comp contDiff_id.neg)).div_const _
  have evenF : Function.Even F := fun r => by simp [F, add_comm]
  obtain ⟨u, hu, eu⟩ := whitney (fun r => (F r).re) (reCLM.contDiff.comp hF)
    (fun r => congrArg Complex.re (evenF r))
  obtain ⟨v, hv, ev⟩ := whitney (fun r => (F r).im) (imCLM.contDiff.comp hF)
    (fun r => congrArg Complex.im (evenF r))
  let G := fun t => (u t : ℂ) + v t * I
  have hG : ContDiff ℝ ∞ G := (ofRealCLM.contDiff.comp hu).add
    ((ofRealCLM.contDiff.comp hv).mul contDiff_const)
  have hFG (t : ℝ) : F t = G (t ^ 2) := by
    dsimp only [G]
    rw [← eu, ← ev, re_add_im]
  have main : EqOn (tr f) (fun r => (r : ℂ)^j.natAbs * G (r ^ 2)) (Ioo (0 : ℝ) 1) := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans (by norm_num) hr.1, hr.2⟩
    have hn : -r ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hr.2, by linarith [hr.1]⟩
    have ht := h Real.pi (ray r) (ray_mem hr')
    rw [show rotate Real.pi (ray r) = ray (-r) by ext i; fin_cases i <;> simp [rotate, ray],
      half_turn] at ht
    change tr f (-r) = (-1 : ℂ)^j.natAbs * tr f r at ht
    rw [eg _ hn, ofReal_neg, ← neg_one_mul (r : ℂ), mul_pow, mul_assoc] at ht
    have ht' := mul_left_cancel₀ (pow_ne_zero j.natAbs (neg_ne_zero.mpr one_ne_zero)) ht
    dsimp only
    rw [← hFG]
    unfold F
    rw [← mul_div_assoc, mul_add, ht', ← eg _ hr']
    ring
  refine ⟨G, hG, ?_⟩
  have hc : Continuous fun r : ℝ => (r : ℂ)^j.natAbs * G (r ^ 2) :=
    (ofRealCLM.continuous.pow _).mul (hG.continuous.comp (continuous_id.pow 2))
  have hall := main.closure (smooth_tr hf).continuous hc
  rw [closure_Ioo zero_ne_one] at hall
  exact fun _ hr => hall hr

end Pipeflow.RegularCart
