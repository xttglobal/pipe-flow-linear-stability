/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination

namespace Pipeflow
open Set Filter
open scoped ComplexConjugate

/-- A nondecreasing flux with equal endpoint values has zero derivative
at each interior point. This lets us work before taking radial integrals. -/
theorem fluxFlat {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt F d r ∧ 0 ≤ d)
    {r d : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt F d r) : d = 0 := by
  have hm : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc <;> rw [interior_Icc]
    · intro t ht
      obtain ⟨_, h, _⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, h, hn⟩ := hd t ht
      exact h.deriv.symm ▸ hn
  have heq : F =ᶠ[nhds r] fun _ => F 0 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    have hx' := Ioo_subset_Icc_self hx
    exact le_antisymm ((hm hx' (right_mem_Icc.mpr zero_le_one) hx'.2).trans_eq he.symm)
      (hm (left_mem_Icc.mpr zero_le_one) hx' hx'.1)
  exact hf.unique ((hasDerivAt_const r (F 0)).congr_of_eventuallyEq heq)

theorem fluxUpper {F m : ℝ → ℝ} {K : ℝ}
    (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ m r) (hne : ∃ r ∈ Ioo (0:ℝ) 1, 0 < m r)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt F d r ∧ K*m r ≤ d) : K ≤ 0 := by
  by_contra! h
  have hh : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt F d r ∧ 0 ≤ d := by
    intro r hr
    obtain ⟨d, hf, hle⟩ := hd r hr
    exact ⟨d, hf, (mul_nonneg h.le (hm r hr)).trans hle⟩
  obtain ⟨r, hr, hp⟩ := hne
  obtain ⟨d, hf, hle⟩ := hd r hr
  exact (mul_pos h hp).not_ge (hle.trans_eq (fluxFlat hc he hh hr hf))

lemma massNonneg (u v w : ℂ) : 0 ≤ modeMass u v w :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

lemma massPos {u v w : ℂ} (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < modeMass u v w := by
  unfold modeMass
  have hu := Complex.normSq_nonneg u
  have hv := Complex.normSq_nonneg v
  have hw := Complex.normSq_nonneg w
  rcases hne with h | h | h <;> linarith [Complex.normSq_pos.mpr h]

lemma shearBound (u v w : ℂ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ‖2 * (r:ℂ) * u * conj w‖ ≤ modeMass u v w := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr.1, Complex.norm_ofNat]
  calc
    2 * r * ‖u‖ * ‖w‖ ≤ 2 * 1 * ‖u‖ * ‖w‖ := by gcongr; exact hr.2.le
    _ ≤ modeMass u v w := by
      unfold modeMass
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      linarith only [sq_nonneg (‖u‖-‖w‖), sq_nonneg ‖v‖]

end Pipeflow
