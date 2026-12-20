/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Geometry of the open cylinder and its compact quotients -/

noncomputable section
namespace Pipeflow.Stokes
open Set Filter
open scoped ContDiff Topology

/-- A local regular defining function of class Cⁿ at each boundary point. -/
def boundaryClass (n : ℕ∞ω) (Ω : Set Point) : Prop :=
  ∀ x ∈ frontier Ω, ∃ F : Point → ℝ, ContDiffAt ℝ n F x ∧
    (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ F y < 0) ∧
    ∃ (v : Point) (b : ℝ), b ≠ 0 ∧ HasDerivAt (fun t : ℝ => F (x + t • v)) b 0

theorem pipeOpen : IsOpen pipe :=
  isOpen_lt (by fun_prop : Continuous fun x : Point => x 0 ^ 2 + x 1 ^ 2)
    (continuous_const (y := (1 : ℝ)))

theorem pipeConnected : IsConnected pipe := by
  suffices Convex ℝ pipe from this.isConnected ⟨0, by simp [pipe]⟩
  intro x hx y hy r s hr hs hrs
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  change y 0 ^ 2 + y 1 ^ 2 < 1 at hy
  simp only [pipe, mem_setOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlt : r * (x 0 ^ 2 + x 1 ^ 2) + s * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ (y 0 ^ 2 + y 1 ^ 2)) hr)
      (mul_le_mul_of_nonneg_left (le_max_right (x 0 ^ 2 + x 1 ^ 2) _) hs)).trans_lt
      (by rw [← add_mul, hrs, one_mul]; exact max_lt hx hy)
  have hn := mul_nonneg (mul_nonneg hr hs)
    (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))
  refine lt_of_le_of_lt ?_ hlt
  linear_combination hn + (r * (x 0 ^ 2 + x 1 ^ 2) + s * (y 0 ^ 2 + y 1 ^ 2)) * hrs

theorem wall (x : Point) : x ∈ frontier pipe ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  refine ⟨fun hx => frontier_lt_subset_eq
    (by fun_prop : Continuous fun y : Point => y 0 ^ 2 + y 1 ^ 2)
    (continuous_const (y := (1 : ℝ))) hx, fun h => ?_⟩
  rw [frontier, pipeOpen.interior_eq]
  refine ⟨?_, fun h' => (ne_of_lt (show x 0 ^ 2 + x 1 ^ 2 < 1 from h')) h⟩
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => t • x := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht' ht''
  have hlt : t ^ 2 < 1 := by
    have : t < 1 := ht'
    have : 0 < t := ht''
    nlinarith
  simp only [pipe, mem_setOf, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, h, mul_one]
  exact hlt

theorem pipeBoundary (n : ℕ∞ω) (hn : n ≤ ∞) : boundaryClass n pipe := by
  let F : Point → ℝ := fun y => y 0 ^ 2 + y 1 ^ 2 - 1
  have hd : ContDiff ℝ ∞ F := by unfold F; fun_prop
  intro x hx
  have h := (wall x).mp hx
  refine ⟨F,(hd.of_le hn).contDiffAt,.of_forall fun y => ?_,x,2,by norm_num,?_⟩
  · simp [F, pipe]
  · have heq : (fun t : ℝ => F (x + t • x)) = (fun t : ℝ => (1 + t) ^ 2 - 1) := by
      ext t
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (1 + t) ^ 2 * h
    rw [heq]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).sub_const 1

theorem pipePeriod (L : ℝ) (x : Point) : x + Pi.single 2 L ∈ pipe ↔ x ∈ pipe := by
  simp [pipe]

theorem pipeBounded : ∃ C : ℝ, ∀ x ∈ pipe, |x 0| ≤ C ∧ |x 1| ≤ C := by
  refine ⟨1,fun x hx => ?_⟩
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  rw [abs_le, abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem pipeProper : pipe ≠ univ := by
  intro h
  have hx : ![1,0,0] ∈ pipe := h.symm ▸ mem_univ _
  simp [pipe] at hx

end Pipeflow.Stokes
