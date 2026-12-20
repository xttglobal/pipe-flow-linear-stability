/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Smooth representatives of radial modes -/

namespace Pipeflow

open Set
open scoped ContDiff

private theorem AxisRegular.representative {j : ℤ} {f : ℝ → ℂ} (h : AxisRegular j f) :
    ∃ F, ContDiff ℝ ∞ F ∧ EqOn F f (Icc (0 : ℝ) 1) := by
  obtain ⟨g, hg, hfg⟩ := h
  refine ⟨fun r : ℝ => (r : ℂ) ^ j.natAbs * g (r ^ 2), ?_, fun r hr => (hfg r hr).symm⟩
  exact (Complex.ofRealCLM.contDiff.pow j.natAbs).mul (hg.comp (contDiff_id.pow 2))

private theorem AxisRegular.replace {j : ℤ} {f F : ℝ → ℂ} (h : AxisRegular j f)
    (he : EqOn F f (Icc (0 : ℝ) 1)) : AxisRegular j F := by
  obtain ⟨g, hg, hfg⟩ := h
  exact ⟨g, hg, fun r hr => (he hr).trans (hfg r hr)⟩

/-- Axis regularity supplies smooth extensions. Only interior points require
agreement of derivatives, so the values outside the closed radius are immaterial. -/
theorem smoothModes {R a : ℝ} {n : ℤ} {s : ℂ} (he : RadialEigen R a n s) :
    ∃ u v w p, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ p ∧
      ModeEquations R a n s u v w p ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0 := by
  obtain ⟨u, v, w, p, ⟨hA, hB, hw, hp, hu1, hv1, hw1, eqs⟩, t, ht, hne⟩ := he
  obtain ⟨A, hAd, eA⟩ := hA.representative
  obtain ⟨B, hBd, eB⟩ := hB.representative
  obtain ⟨W, hWd, eW⟩ := hw.representative
  obtain ⟨P, hPd, eP⟩ := hp.representative
  let U := fun r => (A r + B r) / 2
  let V := fun r => (A r - B r) / (2 * Complex.I)
  have eU : EqOn U u (Icc (0 : ℝ) 1) := by
    intro r hr
    dsimp [U]
    rw [eA hr, eB hr]
    ring
  have eV : EqOn V v (Icc (0 : ℝ) 1) := by
    intro r hr
    dsimp [V]
    rw [eA hr, eB hr, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring
  refine ⟨U, V, W, P, (hAd.add hBd).div_const _, (hAd.sub hBd).div_const _, hWd, hPd, ?_,
    t, ht, ?_⟩
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨hA.replace ?_, hB.replace ?_, hw.replace eW, hp.replace eP,
      (eU h1).trans hu1, (eV h1).trans hv1, (eW h1).trans hw1, ?_⟩
    · intro r hr
      simp only [eU hr, eV hr]
    · intro r hr
      simp only [eU hr, eV hr]
    · intro r hr
      have hI := Icc_mem_nhds hr.1 hr.2
      have eu := eU.eventuallyEq_of_mem hI
      have ev := eV.eventuallyEq_of_mem hI
      have ew := eW.eventuallyEq_of_mem hI
      have ep := eP.eventuallyEq_of_mem hI
      simp only [radialLap, eu.deriv.deriv_eq, ev.deriv.deriv_eq, ew.deriv.deriv_eq,
        eu.deriv_eq, ev.deriv_eq, ew.deriv_eq, ep.deriv_eq,
        eu.eq_of_nhds, ev.eq_of_nhds, ew.eq_of_nhds, ep.eq_of_nhds]
      exact eqs r hr
  · have ht' := Ioo_subset_Icc_self ht
    rwa [eU ht', eV ht', eW ht']

end Pipeflow
