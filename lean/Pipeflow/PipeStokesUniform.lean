/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesGeometry

/-! # Uniform boundary charts for the infinite pipe -/

noncomputable section
namespace Pipeflow.Stokes
open Set
open scoped ContDiff

abbrev Plane := Fin 2 → ℝ

/-- The Euclidean coordinates used in Sohr, I §3.2. An origin and a
surjective distance-preserving map specify a rigid coordinate change. -/
def coordinates (x : Point) (T : Plane → ℝ → Point) : Prop :=
  T 0 0 = x ∧ (∀ z, ∃ y t, T y t = z) ∧ ∀ y t y' t',
    (T y t 0 - T y' t' 0)^2 + (T y t 1 - T y' t' 1)^2 + (T y t 2 - T y' t' 2)^2 =
      (y 0 - y' 0)^2 + (y 1 - y' 1)^2 + (t - t')^2

def chartNorm (h : Plane → ℝ) (y : Plane) : ℝ :=
  |h y| + ‖fderiv ℝ h y‖ + ‖fderiv ℝ (fderiv ℝ h) y‖

/-- Sohr, *The Navier-Stokes Equations*, I §3.2, (3.2.3)–(3.2.5)
and (3.2.7). We use the equivalent C² norm with operator norms of
the first two derivatives. The graph is C² on the closed base ball. -/
def uniformC2 (Ω : Set Point) : Prop :=
  ∃ r β γ : ℝ, 0 < r ∧ 0 < β ∧ 0 < γ ∧ ∀ x ∈ frontier Ω,
    ∃ (T : Plane → ℝ → Point) (h : Plane → ℝ), coordinates x T ∧ h 0 = 0 ∧
      (∀ y, y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 → ContDiffAt ℝ 2 h y ∧ chartNorm h y ≤ γ) ∧
      ∀ y t, y 0 ^ 2 + y 1 ^ 2 < r ^ 2 → h y - β < t → t < h y + β →
        (T y t ∈ frontier Ω ↔ t = h y) ∧ (T y t ∈ Ω ↔ t < h y)

private def chart (x : Point) (y : Plane) (t : ℝ) : Point :=
  ![x 0 * (1+t) - x 1 * y 0, x 1 * (1+t) + x 0 * y 0, x 2 + y 1]

private lemma rigid {x : Point} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    coordinates x (chart x) := by
  refine ⟨?_,?_,?_⟩
  · ext i
    fin_cases i <;> simp [chart]
  · intro z
    refine ⟨![x 0*z 1 - x 1*z 0, z 2 - x 2],x 0*z 0 + x 1*z 1 - 1,?_⟩
    ext i
    fin_cases i <;> simp [chart]
    · linear_combination z 0 * hx
    · linear_combination z 1 * hx
  · intro y t z s
    simp [chart]
    linear_combination ((y 0 - z 0)^2 + (t - s)^2) * hx

private def graph (y : Plane) := Real.sqrt (1 - y 0 ^ 2) - 1

private lemma graphBound :
    ∃ γ : ℝ, 0 < γ ∧ ∀ y : Plane, y 0 ^ 2 + y 1 ^ 2 ≤ (1/2:ℝ)^2 →
      ContDiffAt ℝ 2 graph y ∧ chartNorm graph y ≤ γ := by
  let K : Set Plane := Icc (fun _ => -1/2) (fun _ => 1/2)
  have hc : IsCompact K := isCompact_Icc
  have hd (y : Plane) (hy : y ∈ K) : ContDiffAt ℝ 2 graph y := by
    have h : 1 - y 0 ^ 2 ≠ 0 := by
      have hl : -1/2 ≤ y 0 := hy.1 0
      have hr : y 0 ≤ 1/2 := hy.2 0
      nlinarith
    exact ((show ContDiffAt ℝ 2 (fun z : Plane => 1 - z 0 ^ 2) y by fun_prop).sqrt h).sub
      contDiffAt_const
  have hu : ContinuousOn (chartNorm graph) K := by
    intro y hy
    have h := hd y hy
    have h' := h.fderiv_right (m := 1) (by norm_num)
    have h'' := h'.fderiv_right (m := 0) (by norm_num)
    exact ((h.continuousAt.abs.add h'.continuousAt.norm).add h''.continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hu
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun y hy => ?_⟩
  have hk : y ∈ K := by
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  exact ⟨hd y hk,(le_abs_self _).trans ((hM y hk).trans (le_max_left _ _))⟩

theorem pipeUniform : uniformC2 pipe := by
  obtain ⟨γ,hγ,hg⟩ := graphBound
  refine ⟨1/2,1/2,γ,by norm_num,by norm_num,hγ,fun x hx => ?_⟩
  have hs := (wall x).mp hx
  refine ⟨chart x,graph,rigid hs,by simp [graph],hg,fun y t hy ht _ => ?_⟩
  have h : 0 ≤ 1 - y 0 ^ 2 := by nlinarith [sq_nonneg (y 1)]
  have hsq := Real.sq_sqrt h
  have hn := Real.sqrt_nonneg (1 - y 0 ^ 2)
  have hp : 0 < 1 + t := by
    unfold graph at ht
    nlinarith [sq_nonneg (y 1)]
  have he : chart x y t 0 ^ 2 + chart x y t 1 ^ 2 = (1+t)^2 + y 0 ^ 2 := by
    simp [chart]
    linear_combination ((1+t)^2 + y 0 ^ 2) * hs
  rw [wall, show (chart x y t ∈ pipe) = _ from rfl]
  change (_ ↔ _) ∧ (chart x y t 0 ^ 2 + chart x y t 1 ^ 2 < 1 ↔ _)
  rw [he]
  unfold graph
  constructor <;> constructor <;> intro h' <;> nlinarith

end Pipeflow.Stokes
