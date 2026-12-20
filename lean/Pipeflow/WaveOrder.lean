/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Orders at the axis for the wave variables -/

namespace Pipeflow
open Set
open scoped ContDiff Topology

private theorem scalarOrder {n : ℕ} {f : ℝ → ℂ} (a : ℂ)
    (hf : ContDiff ℝ ∞ f) (ha : AxisRegular n f) :
    RegularOrder n (fun r => a * f r) := by
  obtain ⟨g, hg, hfg⟩ := ha
  refine ⟨contDiff_const.mul hf, fun r => a * g (r ^ 2),
    contDiff_const.mul (hg.comp (contDiff_id.pow 2)), ?_⟩
  intro r hr
  dsimp only
  rw [hfg r hr, Int.natAbs_natCast, mul_left_comm]

/-- Multiplying the radial velocity by the radius compensates for the
lower order of the Cartesian component of order n−1. -/
theorem waveOrder {n : ℕ} {R l c : ℝ} {u v w p : ℝ → ℂ} (hn : 1 ≤ n)
    (he : ModeEquations R l n (-Complex.I * l * c) u v w p)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p) :
    RegularOrder n (radW u) ∧ RegularOrder n (radH l w) ∧ RegularOrder n (radP R p) := by
  obtain ⟨⟨a, ha, eA⟩, ⟨b, hb, eB⟩, hw', hp', _⟩ := he
  refine ⟨?_, scalarOrder (Complex.I * l) hw hw', scalarOrder R hp hp'⟩
  refine ⟨Complex.ofRealCLM.contDiff.mul hu,
    fun r => ((r : ℂ) ^ 2 * a (r ^ 2) + b (r ^ 2)) * (2 : ℂ)⁻¹, ?_, ?_⟩
  · exact (((Complex.ofRealCLM.contDiff.pow 2).mul (ha.comp (contDiff_id.pow 2))).add
      (hb.comp (contDiff_id.pow 2))).mul contDiff_const
  intro r hr
  dsimp only at eA eB ⊢
  have hA : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have hB : ((n : ℤ) - 1).natAbs = n - 1 := by omega
  have hrB : (r : ℂ) * (r : ℂ) ^ (n - 1) = (r : ℂ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  calc
    radW u r = ((r : ℂ) * (u r + Complex.I * v r) +
        (r : ℂ) * (u r - Complex.I * v r)) * (2 : ℂ)⁻¹ := by unfold radW; ring
    _ = _ := by
      rw [eA r hr, eB r hr, hA, hB, pow_succ, ← mul_assoc (r : ℂ) ((r : ℂ) ^ (n - 1)), hrB]
      ring

/-- The Euler derivative preserves the radial order. The product rule
holds in the open interval and the identity extends to both endpoints. -/
theorem RegularOrder.euler {n : ℕ} {f : ℝ → ℂ} (h : RegularOrder n f) :
    RegularOrder n (Pipeflow.euler f) := by
  obtain ⟨hf, g, hg, hfg⟩ := h
  let G := fun r => (n : ℂ) * g r + Pipeflow.euler g r
  have hG : ContDiff ℝ ∞ G := (contDiff_const.mul hg).add (euler_smooth hg)
  refine ⟨euler_smooth hf, G, hG, ?_⟩
  have hi : EqOn (Pipeflow.euler f) (fun r : ℝ => (r : ℂ) ^ n * G r) (Ioo 0 1) := by
    intro r hr
    have he : f =ᶠ[𝓝 r] fun t => (t : ℂ) ^ n * g t :=
      Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hfg
    have hd := (hasDerivAt_pow n (r : ℂ)).comp_ofReal.mul
      ((contDiff_infty_iff_deriv.mp hg).1 r).hasDerivAt
    rw [Pipeflow.euler, he.deriv_eq,
      show deriv (fun t : ℝ => (t : ℂ) ^ n * g t) r = _ from hd.deriv]
    cases n with
    | zero => simp [G, Pipeflow.euler]
    | succ m =>
      simp only [G, Pipeflow.euler, Nat.succ_sub_one, pow_succ]
      ring
  have hc := hi.closure (euler_smooth hf).continuous
    (((Complex.ofRealCLM.contDiff.pow n).mul hG).continuous)
  rw [closure_Ioo zero_ne_one] at hc
  exact fun _ hr => hc hr

end Pipeflow
