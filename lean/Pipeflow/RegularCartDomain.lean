/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartSobolev
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Geometry of the disc and passage from all Sobolev orders to a smooth representative. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set
open scoped ContDiff ENNReal

theorem disc_bounded : Bornology.IsBounded unitDisc :=
  isCompact_Icc.isBounded.subset disc_box

theorem disc_connected : IsConnected unitDisc := by
  have hc : Convex ℝ unitDisc := by
    intro x hx y hy a b ha hb hab
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    change y 0 ^ 2 + y 1 ^ 2 < 1 at hy
    change (a * x 0 + b * y 0)^2 + (a * x 1 + b * y 1)^2 < 1
    have h (u v : ℝ) : (a * u + b * v)^2 ≤ a * u^2 + b * v^2 := by
      have e : (a * u + b * v)^2 = (a+b) * (a*u^2 + b*v^2) - a*b*(u-v)^2 := by ring
      rw [e, hab, one_mul]
      exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    have hlt : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < a + b := by
      rcases ha.eq_or_lt with h₀ | h₀
      · subst a
        simp only [zero_add] at hab
        simpa [hab] using hy
      · linarith [mul_lt_mul_of_pos_left hx h₀, mul_le_mul_of_nonneg_left hy.le hb]
    linarith [h (x 0) (y 0), h (x 1) (y 1)]
  exact hc.isConnected ⟨_, ray_mem (r := 0) ⟨by norm_num, by norm_num⟩⟩

def defining (x : DiscPoint) : ℝ := x 0 ^ 2 + x 1 ^ 2 - 1

theorem disc_smooth {m : ℕ∞ω} : ContDiff ℝ m defining := by unfold defining; fun_prop

theorem disc_sublevel : unitDisc = {x | defining x < 0} := by
  ext x
  simp only [unitDisc, defining, Set.mem_setOf_eq, sub_neg]

theorem disc_regular (x : DiscPoint) (hx : defining x = 0) : fderiv ℝ defining x ≠ 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add x
  have h : HasDerivAt (fun t : ℝ => defining (x + t • x)) (fderiv ℝ defining x x) 0 :=
    (((disc_smooth (m := ∞)).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq
      0 hd (by simp)
  have h' (j : Fin 2) : HasDerivAt (fun t : ℝ => (x + t • x) j ^ 2) (2 * x j * x j) 0 := by
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (x j)).const_add (x j)).pow 2)
  have he := h.unique (((h' 0).add (h' 1)).sub_const 1)
  intro hz
  simp [hz] at he
  unfold defining at hx
  nlinarith

/-- Apply one extension operator at every order, then identify the continuous
representatives supplied at different orders by uniqueness on the whole space. -/
theorem smooth_of_all_orders
    (stein : ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → ∀ ρ : Space d → ℝ, ContDiff ℝ 1 ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∃ E : Scalar d → Scalar d, ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (k : ℕ) (f : Scalar d),
        f ∈ W Ω q k → E f ∈ W univ q k ∧ E f =ᵐ[volume.restrict Ω] f)
    (sobolev : ∀ (d : ℕ), 0 < d → ∀ (q : ℝ≥0∞), 1 ≤ q → q < ⊤ →
      ∀ (m j : ℕ), (d : ℝ≥0∞) < m * q → ∀ f ∈ W (univ : Set (Space d)) q (m+j),
        ∃ g, ContDiff ℝ j g ∧ g =ᵐ[volume] f)
    {f : Scalar 2} (hf : ∀ k, f ∈ H k) :
    ∃ F, ContDiff ℝ ∞ F ∧ F =ᵐ[discMeasure] f := by
  obtain ⟨E, hE⟩ := stein 2 (by norm_num) unitDisc disc_open disc_connected disc_bounded
    defining disc_smooth disc_sublevel disc_regular
  have h (j : ℕ) : ∃ g, ContDiff ℝ j g ∧ g =ᵐ[volume] E f :=
    sobolev 2 (by norm_num) 2 (by norm_num) (by norm_num) 2 j (by norm_num)
      _ (hE 2 (by norm_num) _ _ (hf (2+j))).1
  obtain ⟨F, hF, eF⟩ := h 0
  refine ⟨F, contDiff_infty.mpr fun j => ?_, (show F =ᵐ[discMeasure] E f from ae_restrict_of_ae eF).trans
    (hE 2 (by norm_num) _ _ (hf 0)).2⟩
  obtain ⟨g, hg, eg⟩ := h j
  rwa [Measure.eq_of_ae_eq (eF.trans eg.symm) hF.continuous hg.continuous]

end Pipeflow.RegularCart
