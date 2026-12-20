/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Semigroup inputs for the decay argument

Operators are represented by their graphs. A bounded linear map `R` is the
resolvent at `z` precisely when `R f = u ↔ (u, z • u - f) ∈ A`.
-/

noncomputable section
namespace Pipeflow
open Set
open scoped NNReal

/-- K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution
Equations* (Springer, 2000), Proposition II.3.14(ii), p. 82, and Corollary
II.3.6(a,b,c), p. 76. The first input uses dissipativity as in Definition
II.3.13. Apply it to `A - c`, then use the real resolvent criterion (b)
for `A`. The complex half-plane follows from (c). -/
theorem bookLP
    (hRange : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      (B : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ B → g = 0) →
      (∀ r : ℝ, 0 < r → ∀ u g, (u,g) ∈ B → r*‖u‖ ≤ ‖(r : ℂ) • u - g‖) →
      ((∃ r : ℝ, 0 < r ∧ ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) ↔
        ∀ r : ℝ, 0 < r → ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) ∧
      ((∃ r : ℝ, 0 < r ∧ ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) →
        ∀ r : ℝ, 0 < r → ∃ R : H →L[ℂ] H, ∀ f u, R f = u ↔ (u, (r : ℂ) • u - f) ∈ B))
    (hGen : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (c : ℝ) (A : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ A → g = 0) → List.TFAE [
      (∃ T : ℝ≥0 → H →L[ℂ] H, T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
        (∀ x, Continuous (fun t => T t x)) ∧
        (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) ∧
        ∀ t, ‖T t‖ ≤ Real.exp (c * (t : ℝ))),
      (IsClosed (A : Set (H × H)) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
        ∀ r : ℝ, c < r → ∃ R : H →L[ℂ] H,
          (∀ f u, R f = u ↔ (u, (r : ℂ) • u - f) ∈ A) ∧ ‖((r-c : ℝ) : ℂ) • R‖ ≤ 1),
      (IsClosed (A : Set (H × H)) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
        ∀ z : ℂ, c < z.re → ∃ R : H →L[ℂ] H,
          (∀ f u, R f = u ↔ (u, z • u - f) ∈ A) ∧ ‖R‖ ≤ 1 / (z.re-c))]) :
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ A → g = 0) →
      Dense {u | ∃ g, (u,g) ∈ A} → ∀ c : ℝ,
      (∀ z : ℂ, c < z.re → ∀ u g, (u,g) ∈ A → (z.re-c)*‖u‖ ≤ ‖z • u - g‖) →
      (∃ τ : ℝ, c < τ ∧ ∀ f, ∃ u, (u, (τ : ℂ) • u - f) ∈ A) →
      ∃ T : ℝ≥0 → H →L[ℂ] H, T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
        (∀ x, Continuous (fun t => T t x)) ∧
        (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) ∧
        (∀ t, ‖T t‖ ≤ Real.exp (c * (t : ℝ))) ∧
        ∀ z : ℂ, c < z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A := by
  rintro H _ _ _ _ _ _ A ha hd c hb ⟨τ, hτ, honto⟩
  let B := A.comap ((LinearMap.fst ℂ H H).prod
    (LinearMap.snd ℂ H H + (c : ℂ) • LinearMap.fst ℂ H H))
  have hB (u g : H) : (u,g) ∈ B ↔ (u, g + (c : ℂ) • u) ∈ A := Iff.rfl
  have hop (g : H) (hg : (0,g) ∈ B) : g = 0 := by
    apply ha
    simpa only [smul_zero, add_zero] using (hB _ _).mp hg
  have hdis (r : ℝ) (hr : 0 < r) (u g : H) (hg : (u,g) ∈ B) :
      r*‖u‖ ≤ ‖(r : ℂ) • u - g‖ := by
    have h := hb ((r+c : ℝ) : ℂ) (lt_add_of_pos_left c hr) _ _ ((hB _ _).mp hg)
    simpa only [Complex.add_re, Complex.ofReal_re, add_sub_cancel_right, Complex.ofReal_add, add_smul,
      add_sub_add_right_eq_sub] using h
  have shift (r : ℝ) (u f : H) :
      (u, ((r-c : ℝ) : ℂ) • u - f) ∈ B ↔ (u, (r : ℂ) • u - f) ∈ A := by
    rw [hB, sub_add_eq_add_sub, ← add_smul, ← Complex.ofReal_add, sub_add_cancel]
  have hpos := (hRange H B hop hdis).2 ⟨τ-c, sub_pos.mpr hτ, fun f => by
    obtain ⟨u, hu⟩ := honto f
    exact ⟨u, (shift τ u f).mpr hu⟩⟩
  have hreal (r : ℝ) (hr : c < r) : ∃ R : H →L[ℂ] H,
      (∀ f u, R f = u ↔ (u, (r : ℂ) • u - f) ∈ A) ∧ ‖((r-c : ℝ) : ℂ) • R‖ ≤ 1 := by
    obtain ⟨R, hR⟩ := hpos (r-c) (sub_pos.mpr hr)
    have hi (f u : H) := (hR f u).trans (shift r u f)
    refine ⟨R, hi, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_⟩
    rw [smul_apply, norm_smul, Complex.norm_of_nonneg (sub_nonneg.mpr hr.le),
      one_mul]
    simpa only [Complex.ofReal_re, sub_sub_cancel] using hb (r : ℂ) hr _ _ ((hi f _).mp rfl)
  have hc : IsClosed (A : Set (H × H)) := by
    obtain ⟨R, hR, _⟩ := hreal τ hτ
    have he : (A : Set (H × H)) = {p | R ((τ : ℂ) • p.1 - p.2) = p.1} := by
      ext ⟨u,g⟩
      change (u,g) ∈ A ↔ R ((τ : ℂ) • u - g) = u
      rw [hR, sub_sub_cancel]
    rw [he]
    exact isClosed_eq (R.continuous.comp ((continuous_fst.const_smul (τ : ℂ)).sub
      continuous_snd)) continuous_fst
  have h := hGen H c A ha
  obtain ⟨T, h₀, hadd, hcont, hder, hbound⟩ := (h.out 1 0 rfl rfl).mp ⟨hc, hd, hreal⟩
  refine ⟨T, h₀, hadd, hcont, hder, hbound, fun z hz f => ?_⟩
  obtain ⟨R, hR, _⟩ := ((h.out 1 2 rfl rfl).mp ⟨hc, hd, hreal⟩).2.2 z hz
  exact ⟨R f, (hR f _).mp rfl⟩

/-- K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution
Equations* (Springer, 2000), Proposition II.6.4 with Definition II.6.3,
p. 146. The extra initial value equation follows by evaluating the orbit at zero. -/
theorem bookIntegrated
    (k : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ x v, (Continuous v ∧
        ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A) ↔
          v = fun t => T t x) :
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ x v, (Continuous v ∧ v 0 = x ∧
        ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A) ↔
          v = fun t => T t x := by
  intro H _ _ _ _ _ _ A T h₀ hadd hcont hder x v
  have h := k H A T h₀ hadd hcont hder x v
  refine ⟨fun hv => h.mp ⟨hv.1, hv.2.2⟩, fun hv => ?_⟩
  obtain ⟨hc, hi⟩ := h.mpr hv
  exact ⟨hc, by rw [hv]; exact congrArg (fun L : H →L[ℂ] H => L x) h₀, hi⟩

end Pipeflow
