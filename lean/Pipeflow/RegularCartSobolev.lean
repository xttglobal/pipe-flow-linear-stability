/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Sobolev spaces via weak partial derivatives, and multiplication on the disc. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Scalar (d : ℕ) := Space d → ℂ

/-- The possible weak partial derivatives of a representative. When `wall` is
true, the identity is for the zero extensions to the ambient space. -/
def partials {d : ℕ} (Ω : Set (Space d)) (wall : Prop) (i : Fin d)
    (f : Scalar d) : Set (Scalar d) :=
  {g | ∀ φ : Scalar d, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (wall ∨ tsupport φ ⊆ Ω) →
    (∫ x, φ x * g x ∂volume.restrict Ω) =
      -∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂volume.restrict Ω}

/-- Representatives of the integer order Sobolev space W^{k,q}(Ω). -/
def W {d : ℕ} (Ω : Set (Space d)) (q : ℝ≥0∞) : ℕ → Set (Scalar d)
  | 0 => {f | MemLp f q (volume.restrict Ω)}
  | k+1 => {f | f ∈ W Ω q k ∧ ∀ i, ∃ g ∈ W Ω q k, g ∈ partials Ω False i f}

abbrev H := W unitDisc 2

variable {k : ℕ} {f g c φ : Scalar 2} {i : Fin 2}

theorem disc_box : unitDisc ⊆ Icc (fun _ => -1) (fun _ => 1) := by
  intro x hx
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  constructor <;> intro j <;> fin_cases j <;> simp <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem mul_memLp (hc : Continuous c) (hf : MemLp f 2 discMeasure) :
    MemLp (fun x => c x * f x) 2 discMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin 2 => (-1 : ℝ))
    (b := fun _ => 1)).exists_bound_of_continuousOn hc.continuousOn
  apply hf.mul' (p := ⊤)
  apply memLp_top_of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem disc_open.measurableSet] with x hx
  exact hC x (disc_box hx)

theorem test_int (hf : MemLp f 2 discMeasure) (hφ : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) : Integrable (fun x => φ x * f x) discMeasure := by
  letI : IsLocallyFiniteMeasure discMeasure := by unfold discMeasure; infer_instance
  exact (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hφ.continuous k

theorem mem_H_succ : f ∈ H (k+1) ↔
    f ∈ H k ∧ ∀ i, ∃ g ∈ H k, g ∈ partials unitDisc False i f := by
  change f ∈ W unitDisc 2 (k+1) ↔ _
  rw [W]
  rfl

theorem H_memLp (hf : f ∈ H k) : MemLp f 2 discMeasure := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih (mem_H_succ.mp hf).1

theorem H_add (hf : f ∈ H k) (hg : g ∈ H k) : (fun x => f x + g x) ∈ H k := by
  induction k generalizing f g with
  | zero => exact (H_memLp hf).add (H_memLp hg)
  | succ k ih =>
    obtain ⟨hf, df⟩ := mem_H_succ.mp hf
    obtain ⟨hg, dg⟩ := mem_H_succ.mp hg
    refine mem_H_succ.mpr ⟨ih hf hg, fun i => ?_⟩
    obtain ⟨f', hf', ef⟩ := df i
    obtain ⟨g', hg', eg⟩ := dg i
    refine ⟨_, ih hf' hg', ?_⟩
    intro φ hφ kφ hs
    have kd : HasCompactSupport (D i φ) := kφ.fderiv_apply ℝ _
    simp only [mul_add]
    erw [integral_add (test_int (H_memLp hf') hφ kφ) (test_int (H_memLp hg') hφ kφ),
      integral_add (test_int (H_memLp hf) (smooth_D hφ i) kd)
        (test_int (H_memLp hg) (smooth_D hφ i) kd), ef _ hφ kφ hs, eg _ hφ kφ hs]
    simp only [neg_add]
    rfl

private theorem weak_mul (hc : ContDiff ℝ ∞ c) (hf : MemLp f 2 discMeasure)
    (hg : MemLp g 2 discMeasure) (eg : g ∈ partials unitDisc False i f) :
    (fun x => D i c x * f x + c x * g x) ∈ partials unitDisc False i (fun x => c x * f x) := by
  intro φ hφ kφ hs
  have kd : HasCompactSupport (D i φ) := kφ.fderiv_apply ℝ _
  have h₁ := test_int (mul_memLp (smooth_D hc i).continuous hf) hφ kφ
  have h₂ := test_int (mul_memLp hc.continuous hg) hφ kφ
  have h₃ := test_int (mul_memLp hc.continuous hf) (smooth_D hφ i) kd
  have he := eg _ (hφ.mul hc) (kφ.mul_right (f' := c))
    (Or.inr (tsupport_mul_subset_left.trans (hs.resolve_left id)))
  have hh : (fun x => fderiv ℝ (fun y => φ y * c y) x (Pi.single i 1) * f x) =
      fun x => φ x * (D i c x * f x) + D i φ x * (c x * f x) := by
    funext x
    unfold D
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hc.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  erw [hh, integral_add h₁ h₃] at he
  simp only [mul_assoc] at he
  simp only [mul_add]
  erw [integral_add h₁ h₂, he]
  change _ = -∫ x, D i φ x * (c x * f x) ∂discMeasure
  ring

theorem H_mul (hc : ContDiff ℝ ∞ c) (hf : f ∈ H k) : (fun x => c x * f x) ∈ H k := by
  induction k generalizing f c with
  | zero => exact mul_memLp hc.continuous (H_memLp hf)
  | succ k ih =>
    obtain ⟨hf, df⟩ := mem_H_succ.mp hf
    refine mem_H_succ.mpr ⟨ih hc hf, fun i => ?_⟩
    obtain ⟨g, hg, eg⟩ := df i
    exact ⟨_, H_add (ih (smooth_D hc i) hf) (ih hc hg), weak_mul hc (H_memLp hf) (H_memLp hg) eg⟩

end Pipeflow.RegularCart
