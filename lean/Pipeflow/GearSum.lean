/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.GearSumGraph
import Pipeflow.GearSumShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Common semigroup estimates for a family of Hilbert spaces -/

noncomputable section
namespace Pipeflow
open Set GearSum
open scoped NNReal

/-- Apply the stability theorem once on the Hilbert direct sum. Projecting the
integrated orbit back to the initial coordinate preserves the growth bound.

The semigroup hypotheses are written with graphs and right derivatives at zero.
References are to K.-J. Engel and R. Nagel, *One-Parameter Semigroups for
Linear Evolution Equations*.

* `hLP` is the shifted Lumer–Phillips criterion, Theorem II.3.15 with
  Proposition II.3.14, the rescaling in II.2.2 and Theorem II.1.10.
* `hIntegrated` is Proposition II.6.4 with Definition II.6.3.
* `hGP` is Theorem V.1.11 (Gearhart–Prüss–Greiner). Equations (1.6) and
  (1.7) of Chapter V express stability by a negative growth exponent.
  Equation (1.14) bounds the inverse on the open right half-plane. -/
theorem gearSum
    (hLP : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ A → g = 0) →
      Dense {u | ∃ g, (u,g) ∈ A} → ∀ c : ℝ,
      (∀ z : ℂ, c < z.re → ∀ u g, (u,g) ∈ A → (z.re-c)*‖u‖ ≤ ‖z • u - g‖) →
      (∃ τ : ℝ, c < τ ∧ ∀ f, ∃ u, (u, (τ : ℂ) • u - f) ∈ A) →
      ∃ T : ℝ≥0 → H →L[ℂ] H, T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
        (∀ x, Continuous (fun t => T t x)) ∧
        (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) ∧
        (∀ t, ‖T t‖ ≤ Real.exp (c * (t : ℝ))) ∧
        ∀ z : ℂ, c < z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A)
    (hIntegrated : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ x v, (Continuous v ∧ v 0 = x ∧
        ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A) ↔
          v = fun t => T t x)
    (hGP : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ((∃ M c : ℝ, 1 ≤ M ∧ c < 0 ∧ ∀ t, ‖T t‖ ≤ M * Real.exp (c * (t : ℝ))) ↔
        ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 < z.re →
          (∀ f, ∃ u, (u, z • u - f) ∈ A) ∧
          ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖))
    {ι : Type} (H : ι → Type) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (A : ∀ i, Submodule ℂ (H i × H i)) {ω η B : ℝ} (hω : ω < η) (hB : 1 ≤ B)
    (ha : ∀ i g, (0,g) ∈ A i → g = 0)
    (hd : ∀ i, Dense {u | ∃ g, (u,g) ∈ A i})
    (hdiss : ∀ i (z : ℂ), 1 < z.re → ∀ u g, (u,g) ∈ A i → (z.re-1)*‖u‖ ≤ ‖z • u - g‖)
    (hr : ∀ i (z : ℂ), ω ≤ z.re → ∀ f, ∃ u, (u,z • u - f) ∈ A i)
    (hb : ∀ i (z : ℂ), ω ≤ z.re → ∀ u g, (u,g) ∈ A i → ‖u‖ ≤ B * ‖z • u - g‖) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i (x : H i), ∃ v : ℝ≥0 → H i,
       (Continuous v ∧ v 0 = x ∧ ∀ t : ℝ≥0,
          ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A i) ∧
       ∀ t : ℝ≥0, ‖v t‖ ≤ C * Real.exp (η * (t : ℝ)) * ‖x‖ := by
  classical
  rcases subsingleton_or_nontrivial (lp H 2) with hsub | hn
  · refine ⟨1, le_rfl, fun i x => ?_⟩
    have hx : x = 0 := by
      rw [← lp.single_apply_self (E := H) 2 i x, hsub.elim (lp.single (E := H) 2 i x) 0]
      rfl
    subst x
    refine ⟨fun _ => 0, ⟨continuous_const, rfl, fun t => ?_⟩, fun _ => by simp⟩
    simp only [intervalIntegral.integral_zero, sub_zero]
    exact (A i).zero_mem
  have hB₀ := zero_le_one.trans hB
  have hs := onto A hB₀ hr hb
  let τ := max 1 ω + 1
  have hτ : 1 < τ := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hωτ : ω ≤ τ := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨T,h0,hm,hc,hg,_,_⟩ :=
    hLP _ (graph A) (singleValued A ha) (GearSum.dense A hd) 1 (dissipative A hdiss)
      ⟨τ,hτ,hs (τ : ℂ) hωτ⟩
  obtain ⟨C,hC,hT⟩ := growth hGP (graph A) T h0 hm hc hg hω hB₀ hs (bound A hB₀ hb)
  refine ⟨C,hC,fun i x => ?_⟩
  let y := lp.single (E := H) 2 i x
  let L := lp.evalCLM ℂ H 2 i
  have hL : L y = x := lp.single_apply_self (E := H) 2 i x
  let v := fun t => T t y
  have hv := (hIntegrated _ (graph A) T h0 hm hc hg y v).mpr rfl
  refine ⟨fun t => L (v t), ⟨L.continuous.comp hv.1, ?_, ?_⟩, ?_⟩
  · exact (congrArg L hv.2.1).trans hL
  · intro t
    have hi : IntervalIntegrable (fun s : ℝ => v s.toNNReal) MeasureTheory.volume 0 (t : ℝ) :=
      (hv.1.comp continuous_real_toNNReal).intervalIntegrable _ _
    change ((∫ s in (0 : ℝ)..(t : ℝ), L (v s.toNNReal)), L (v t) - x) ∈ A i
    rw [L.intervalIntegral_comp_comm hi, ← hL, ← map_sub]
    exact hv.2.2 t i
  · intro t
    calc
      ‖L (v t)‖ ≤ ‖T t y‖ := lp.norm_apply_le_norm (by norm_num) (v t) i
      _ ≤ ‖T t‖ * ‖y‖ := (T t).le_opNorm y
      _ ≤ C * Real.exp (η * (t : ℝ)) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (hT t) (norm_nonneg _)
      _ = _ := by rw [show ‖y‖ = ‖x‖ from lp.norm_single (by norm_num) i x]

end Pipeflow
