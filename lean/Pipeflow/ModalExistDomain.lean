/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistPull
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {m : ℕ}
abbrev Scalar (Ω : Set (Fin m → ℝ)) := Lp ℂ 2 (volume.restrict Ω)
abbrev Fields (Ω : Set (Fin m → ℝ)) (k : ℕ) := PiLp 2 (fun _ : Fin k => Scalar Ω)

/-- A weak partial derivative on Ω. In the wall case take the derivative
of the zero extension. On C¹ domains the resulting space is H¹₀ by
H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Proposition 9.18, (i) ⇔ (iii). -/
def partialOn (Ω : Set (Fin m → ℝ)) (wall : Prop) (i : Fin m) (f g : Scalar Ω) : Prop :=
  ∀ φ : (Fin m → ℝ) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (wall ∨ tsupport φ ⊆ Ω) →
    (∫ x, φ x * g x ∂volume.restrict Ω) =
      -∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂volume.restrict Ω

/-- A local regular defining function. The transverse derivative condition
is written using a line through the boundary point. -/
def defining (Ω : Set (Fin m → ℝ)) (x : Fin m → ℝ) (φ : (Fin m → ℝ) → ℝ) : Prop :=
  ContDiffAt ℝ 1 φ x ∧ (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ φ y < 0) ∧
    ∃ (v : Fin m → ℝ) (b : ℝ), b ≠ 0 ∧ HasDerivAt (fun t : ℝ => φ (x + t • v)) b 0

def cOne (Ω : Set (Fin m → ℝ)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ φ, defining Ω x φ

def cOneOne (Ω : Set (Fin m → ℝ)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ φ, defining Ω x φ ∧
    ∃ K, ∃ V ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ φ) V

/-- At every point a cone ending in a ball of uniform radius fits in Ω. -/
def cone (Ω : Set (Fin m → ℝ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∃ y, ∀ z ∈ Metric.ball y r, segment ℝ x z ⊆ Ω

theorem discRegular : cOneOne unitDisc := by
  let φ : DiscPoint → ℝ := fun y => y 0 ^ 2 + y 1 ^ 2 - 1
  have hd : ContDiff ℝ 2 φ := by unfold φ; fun_prop
  intro x hx
  have h : x 0 ^ 2 + x 1 ^ 2 = 1 :=
    frontier_lt_subset_eq (by fun_prop : Continuous fun y : DiscPoint => y 0 ^ 2 + y 1 ^ 2)
      (continuous_const (y := (1 : ℝ))) hx
  refine ⟨φ, ⟨(hd.of_le (by norm_num)).contDiffAt, .of_forall fun y => ?_,
      x, 2, by norm_num, ?_⟩, ?_⟩
  · simp [φ, unitDisc]
  · have heq : (fun t : ℝ => φ (x + t • x)) = (fun t : ℝ => (1 + t) ^ 2 - 1) := by
      ext t
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (1 + t) ^ 2 * h
    rw [heq]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).sub_const 1
  · exact (hd.fderiv_right (m := 1) (by norm_num)).contDiffAt.exists_lipschitzOnWith

theorem discCOne : cOne unitDisc := by
  intro x hx
  obtain ⟨φ, hφ, _⟩ := discRegular x hx
  exact ⟨φ, hφ⟩

theorem discConvex : Convex ℝ unitDisc := by
  intro x hx y hy r s hr hs hrs
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  change y 0 ^ 2 + y 1 ^ 2 < 1 at hy
  simp only [unitDisc, mem_setOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlt : r * (x 0 ^ 2 + x 1 ^ 2) + s * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ (y 0 ^ 2 + y 1 ^ 2)) hr)
      (mul_le_mul_of_nonneg_left (le_max_right (x 0 ^ 2 + x 1 ^ 2) _) hs)).trans_lt
      (by rw [← add_mul, hrs, one_mul]; exact max_lt hx hy)
  have hn := mul_nonneg (mul_nonneg hr hs)
    (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))
  refine lt_of_le_of_lt ?_ hlt
  linear_combination hn + (r * (x 0 ^ 2 + x 1 ^ 2) + s * (y 0 ^ 2 + y 1 ^ 2)) * hrs

theorem origin_mem : (0 : DiscPoint) ∈ unitDisc := by simp [unitDisc]

theorem discConnected : IsConnected unitDisc := discConvex.isConnected ⟨0, origin_mem⟩

theorem discCone : cone unitDisc := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp discOpen _ origin_mem
  exact ⟨r, hr, fun _ hx => ⟨0, fun _ hz => discConvex.segment_subset hx (hball hz)⟩⟩

end Pipeflow.Modal
