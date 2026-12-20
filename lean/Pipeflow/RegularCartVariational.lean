/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartDomain

/-! Testing the Cartesian second derivatives for the Stokes and scalar regularity theorems. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set
open scoped ContDiff ENNReal

theorem zero_partial {d : ℕ} {Ω : Set (Space d)} {i : Fin d} :
    (0 : Scalar d) ∈ partials Ω False i 0 := by
  intro φ _ _ _
  simp

theorem zero_mem_W {d : ℕ} {Ω : Set (Space d)} {q : ℝ≥0∞} (k : ℕ) :
    (0 : Scalar d) ∈ W Ω q k := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih =>
    rw [W]
    exact ⟨ih, fun _ => ⟨0, ih, zero_partial⟩⟩

theorem interior {v w : DiscScalar} {i : Fin 2} (h : DiscD True i v w) :
    ⇑w ∈ partials unitDisc False i v :=
  fun φ hφ kφ _ => h φ hφ kφ (Or.inl trivial)

theorem H_one {v : DiscScalar} {dv : Fin 2 → DiscScalar} (h : ∀ i, DiscD True i v (dv i)) :
    ⇑v ∈ H 1 :=
  mem_H_succ.mpr ⟨Lp.memLp v, fun i => ⟨_, Lp.memLp (dv i), interior (h i)⟩⟩

variable {φ F : Scalar 2} {v dd : Fin 2 → DiscScalar} {p g : DiscScalar} {j : Fin 2}

private theorem tested_lap (hdd : ∀ i, DiscD False i (v i) (dd i))
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (hs : tsupport φ ⊆ unitDisc) :
    (∫ x, φ x * (dd 0 x + dd 1 x) ∂discMeasure) =
      -∑ i, ∫ x, D i φ x * v i x ∂discMeasure := by
  simp only [mul_add, Fin.sum_univ_two]
  rw [integral_add (test_int (Lp.memLp (dd 0)) hφ kφ) (test_int (Lp.memLp (dd 1)) hφ kφ),
    hdd 0 _ hφ kφ (Or.inr hs), hdd 1 _ hφ kφ (Or.inr hs), neg_add]
  rfl

theorem tested_poisson (hdd : ∀ i, DiscD False i (v i) (dd i))
    (h : ∀ᵐ x ∂discMeasure, F x = -(dd 0 x + dd 1 x))
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (hs : tsupport φ ⊆ unitDisc) :
    (∫ x, φ x * F x ∂discMeasure) = ∑ i, ∫ x, D i φ x * v i x ∂discMeasure := by
  rw [integral_congr_ae (show (fun x => φ x * F x) =ᵐ[discMeasure]
    fun x => -(φ x * (dd 0 x + dd 1 x)) by
      filter_upwards [h] with x hx
      rw [hx, mul_neg]), integral_neg, tested_lap hdd hφ kφ hs, neg_neg]

theorem tested_stokes {ν : ℝ} (hdd : ∀ i, DiscD False i (v i) (dd i))
    (hp : DiscD False j p g)
    (h : ∀ᵐ x ∂discMeasure, F x = -(ν : ℂ) * (dd 0 x + dd 1 x) + g x)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (hs : tsupport φ ⊆ unitDisc) :
    (∫ x, φ x * F x ∂discMeasure) =
      ν * (∑ i, ∫ x, D i φ x * v i x ∂discMeasure) - ∫ x, D j φ x * p x ∂discMeasure := by
  have ht : Integrable (fun x => φ x * (dd 0 x + dd 1 x)) discMeasure :=
    test_int ((Lp.memLp (dd 0)).add (Lp.memLp (dd 1))) hφ kφ
  rw [integral_congr_ae (show (fun x => φ x * F x) =ᵐ[discMeasure]
    fun x => -(ν : ℂ) * (φ x * (dd 0 x + dd 1 x)) + φ x * g x by
      filter_upwards [h] with x hx
      rw [hx]
      ring), integral_add (ht.const_mul _) (test_int (Lp.memLp g) hφ kφ),
    integral_const_mul, tested_lap hdd hφ kφ hs, hp _ hφ kφ (Or.inr hs), neg_mul_neg]
  rfl

end Pipeflow.RegularCart
