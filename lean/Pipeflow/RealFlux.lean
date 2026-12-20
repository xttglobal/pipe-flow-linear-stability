/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FluxMaximum

namespace Pipeflow
open Set
open scoped ComplexConjugate

/-- Adding the shear correction to the real flux preserves its endpoint
values and bounds the real part of the spectral parameter. -/
theorem realFlux {R a b : ℝ} {n : ℤ} {s : ℂ} {u v w F : ℝ → ℂ} (hR : 0 < R)
    (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt F d r ∧
      (dissipation a n + R*s.re) * (r * modeMass (u r) (v r) (w r)) -
        R * (2*r^2*(u r * conj (w r)).re) ≤ d.re)
    (hs : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ G 0 = 0 ∧ G 1 = 0 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ G r ∧
        2 * r^2 * (u r * conj (w r)).re ≤ b * r * modeMass (u r) (v r) (w r) + deriv G r) :
    s.re ≤ b - dissipation a n / R := by
  obtain ⟨G, hG, hG₀, hG₁, hshear⟩ := hs
  have hK : dissipation a n + R * (s.re - b) ≤ 0 := by
    refine fluxUpper (F := fun r => (F r).re + R * G r)
      (m := fun r => r * modeMass (u r) (v r) (w r)) ?_ ?_ ?_ ?_ ?_
    · exact (Complex.continuous_re.comp_continuousOn' hc).add (continuousOn_const.mul hG)
    · rw [he, hG₀, hG₁]
    · exact fun r hr => mul_nonneg hr.1.le (massNonneg _ _ _)
    · obtain ⟨r, hr, h⟩ := hne
      exact ⟨r, hr, mul_pos hr.1 (massPos h)⟩
    · intro r hr
      obtain ⟨d, hf, hle⟩ := hd r hr
      obtain ⟨hg, hbound⟩ := hshear r hr
      have hre : HasDerivAt (fun t => (F t).re) d.re r :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hf
      refine ⟨d.re + R * deriv G r, hre.add (hg.hasDerivAt.const_mul R), ?_⟩
      linear_combination hle + R * hbound
  rw [le_sub_comm, div_le_iff₀ hR]
  linear_combination hK

#print axioms realFlux

end Pipeflow
