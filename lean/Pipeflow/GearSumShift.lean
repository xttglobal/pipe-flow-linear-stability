/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Shift the right half-plane to use the stability theorem -/

noncomputable section
namespace Pipeflow.GearSum

open Set
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def shift (a : ℝ) (T : ℝ≥0 → E →L[ℂ] E) (t : ℝ≥0) : E →L[ℂ] E :=
  (Real.exp (a * (t : ℝ)) : ℂ) • T t

private theorem shiftZero (a : ℝ) {T : ℝ≥0 → E →L[ℂ] E} (h0 : T 0 = 1) :
    shift a T 0 = 1 := by simp [shift, h0]

private theorem cancelShift (a : ℝ) (T : ℝ≥0 → E →L[ℂ] E) : shift a (shift (-a) T) = T := by
  funext t
  simp only [shift, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_smul]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private theorem shiftDeriv (a : ℝ) {T : ℝ≥0 → E →L[ℂ] E} (h0 : T 0 = 1) {x y : E}
    (h : HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) :
    HasDerivWithinAt (fun t : ℝ => shift a T t.toNNReal x) (y + (a : ℂ) • x) (Ici 0) 0 := by
  have he : HasDerivAt (fun t : ℝ => (Real.exp (a*t) : ℂ)) (a : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp.ofReal_comp
  refine ((he.hasDerivWithinAt.smul h).congr_deriv ?_).congr_of_mem ?_ (mem_Ici.mpr le_rfl)
  · simp [h0]
  · intro t ht
    change (Real.exp (a * (t.toNNReal : ℝ)) : ℂ) • T t.toNNReal x =
      (Real.exp (a * t) : ℂ) • T t.toNNReal x
    rw [Real.coe_toNNReal t (mem_Ici.mp ht)]

/-- Apply K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear
Evolution Equations*, Theorem V.1.11, p. 302, to the rescaled semigroup.
The hypothesis uses (1.6) and (1.7) on p. 299 for uniform exponential
stability and (1.14) on p. 302 for the uniform inverse bound. -/
theorem growth
    (hGP : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ((∃ M c : ℝ, 1 ≤ M ∧ c < 0 ∧ ∀ t, ‖T t‖ ≤ M * Real.exp (c * (t : ℝ))) ↔
        ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 < z.re →
          (∀ f, ∃ u, (u, z • u - f) ∈ A) ∧
          ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖))
    [CompleteSpace E] (A : Submodule ℂ (E × E)) (T : ℝ≥0 → E →L[ℂ] E)
    (h0 : T 0 = 1) (hm : ∀ s t, T (s+t) = T s * T t)
    (hc : ∀ x, Continuous (fun t => T t x))
    (hg : ∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0)
    {ω η B : ℝ} (hω : ω < η) (hB : 0 ≤ B)
    (hr : ∀ z : ℂ, ω ≤ z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A)
    (hb : ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ‖T t‖ ≤ C * Real.exp (η * (t : ℝ)) := by
  let G := A.comap ((LinearMap.fst ℂ E E).prod
    (LinearMap.snd ℂ E E + (η : ℂ) • LinearMap.fst ℂ E E))
  have hG (x y : E) : (x,y) ∈ G ↔ (x,y + (η : ℂ) • x) ∈ A := Iff.rfl
  have hgen (x y : E) : (x,y) ∈ G ↔
      HasDerivWithinAt (fun t : ℝ => shift (-η) T t.toNNReal x) y (Ici 0) 0 := by
    rw [hG, hg]
    constructor
    · intro h
      simpa only [Complex.ofReal_neg, neg_smul, add_neg_cancel_right] using shiftDeriv (-η) h0 h
    · intro h
      simpa only [cancelShift] using shiftDeriv η (shiftZero (-η) h0) h
  have hmul (s t) : shift (-η) T (s+t) = shift (-η) T s * shift (-η) T t := by
    simp only [shift, NNReal.coe_add, mul_add, Real.exp_add, Complex.ofReal_mul, hm,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  have hcont (x : E) : Continuous (fun t => shift (-η) T t x) := by
    change Continuous (fun t : ℝ≥0 => (Real.exp (-η * (t : ℝ)) : ℂ) • T t x)
    exact Continuous.smul (by fun_prop) (hc x)
  have hres (z : ℂ) (hz : 0 < z.re) : (∀ f, ∃ u, (u,z • u - f) ∈ G) ∧
      ∀ u g, (u,g) ∈ G → ‖u‖ ≤ B * ‖z • u - g‖ := by
    have hz' : ω ≤ (z + η).re := hω.le.trans (le_add_of_nonneg_left hz.le)
    constructor
    · intro f
      obtain ⟨u,hu⟩ := hr _ hz' f
      refine ⟨u, (hG _ _).mpr ?_⟩
      rw [sub_add_eq_add_sub, ← add_smul]
      exact hu
    · intro u g h
      simpa only [add_smul, add_sub_add_right_eq_sub] using hb _ hz' _ _ ((hG _ _).mp h)
  obtain ⟨M,c,hM,hn,h⟩ :=
    (hGP E G _ (shiftZero (-η) h0) hmul hcont hgen).mpr ⟨B,hB,hres⟩
  refine ⟨M,hM, fun t => ?_⟩
  have ht : ‖shift (-η) T t‖ ≤ M :=
    (h t).trans <| mul_le_of_le_one_right (zero_le_one.trans hM)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le t.coe_nonneg))
  rw [shift, norm_smul, Complex.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg,
    inv_mul_eq_div] at ht
  exact (div_le_iff₀ (Real.exp_pos _)).mp ht

end Pipeflow.GearSum
