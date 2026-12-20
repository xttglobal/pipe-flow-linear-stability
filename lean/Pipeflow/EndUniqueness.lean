/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

namespace Pipeflow
open Set

/-- The determinant of two solutions is constant, including at the endpoints
where the system only assumes continuity. -/
private theorem endWronskian {y b w σ lam : ℝ} {f p g q : ℝ → ℂ}
    (hf : EndSystem y b w σ lam f p) (hg : EndSystem y b w σ lam g q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f s * q s - p s * g s = f 0 * q 0 - p 0 * g 0 := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (f * q - p * g) 0 t := by
    intro t ht
    obtain ⟨df, dp⟩ := hf.2.2 t ht
    obtain ⟨dg, dq⟩ := hg.2.2 t ht
    refine ((df.mul dq).sub (dp.mul dg)).congr_deriv ?_
    ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := f * q - p * g) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv)
  have hi : EqOn (f * q - p * g) (fun _ => c) (Ioo (0 : ℝ) 1) := fun _ ht => hc _ ht
  have h := hi.of_subset_closure
    ((hf.1.mul hg.2.1).sub (hf.2.1.mul hg.1)) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  exact (h hs).trans (h (left_mem_Icc.mpr zero_le_one)).symm

/-- The initial value and flux are the coefficients in the basis of the
two normalized columns on the last interval. -/
theorem endSuperposition {y b w σ lam : ℝ} {A B f p : ℝ → ℂ}
    (hA : EndColumn y b w σ lam 1 0 A) (hB : EndColumn y b w σ lam 0 1 B)
    (hf : EndSystem y b w σ lam f p) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 * A s + p 0 * B s := by
  obtain ⟨r, hAr, hA0, hr0⟩ := hA
  obtain ⟨q, hBq, hB0, hq0⟩ := hB
  intro s hs
  have hAB := endWronskian hAr hBq hs
  have hfB := endWronskian hf hBq hs
  have hAf := endWronskian hAr hf hs
  simp only [hA0, hr0, hB0, hq0, mul_one, one_mul, mul_zero, zero_mul, sub_zero] at hAB hfB hAf
  calc
    f s = f s * (A s * q s - r s * B s) := by rw [hAB, mul_one]
    _ = f 0 * A s + p 0 * B s := by rw [← hfB, ← hAf]; ring

#print axioms endSuperposition

end Pipeflow
