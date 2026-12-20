/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SixBranch
import Pipeflow.SixFrobenius
import Pipeflow.GlobalSix

/-! # Analyticity of the regular branch after division by rⁿ -/
noncomputable section
namespace Pipeflow
open GlobalSix Filter Set
open scoped Topology

/-- Existence uses Coddington and Carlson, *Linear Ordinary Differential
Equations*, Theorem 6.1. Equality with the smooth solution at positive radii
uses the two singular projections. -/
theorem sixGerm
    (hCC : ∀ d : ℕ, 1 ≤ d → ∀ τ ρ : ℝ, 0 < ρ →
      ∀ B : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), AnalyticOnNhd ℂ B (Metric.ball (τ:ℂ) ρ) →
      ∀ (μ : ℂ) (v : Fin d → ℂ), v ≠ 0 → B τ v = μ • v →
      (∀ k : ℕ, 0 < k → ∀ w, B τ w = (μ + k) • w → w = 0) →
      ∃ P : ℂ → Fin d → ℂ, AnalyticOnNhd ℂ P (Metric.ball (τ:ℂ) ρ) ∧ P τ = v ∧
        ∀ t : ℝ, 0 < |t-τ| → |t-τ| < ρ →
          ∃ y, HasDerivAt (fun r : ℝ => ((|r-τ|:ℝ):ℂ)^μ • P r) y t ∧
            (t-τ) • y = B t (((|t-τ|:ℝ):ℂ)^μ • P t))
    {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}
    (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W) :
    ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), state Y Ω W r = (r:ℂ)^n • F ((r:ℂ)^2) := by
  obtain ⟨g, hg, h⟩ := factor hm
  have he := fun r hr => factor_eq hm hg h (r := r) hr
  have hi := initial (l := l) (κ := κ) (c := c) hn hg he
  obtain ⟨F, hF, h0, hd⟩ := frobenius hCC hn hi
  let u := fun r : ℝ => g r - F ((r:ℂ)^2)
  have hu : ContinuousAt u 0 := hg.continuous.continuousAt.sub
    ((show ContinuousAt F (((0:ℝ):ℂ)^2) by simpa using hF.continuousAt).comp
      (f := fun r : ℝ => (r:ℂ)^2) (Complex.continuous_ofReal.pow 2).continuousAt)
  have hz : u 0 = 0 := by simp [u, h0]
  have heq : ∀ᶠ r in 𝓝[>] (0:ℝ), u r = 0 := by
    refine agree (l := l) (κ := κ) (c := c) hn hu hz ?_
    filter_upwards [hd, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr hr'
    obtain ⟨d, hd', hd''⟩ := hr
    refine ⟨_, ((hg.differentiable (by simp) r).hasDerivAt.sub hd'), ?_⟩
    rw [smul_sub, he r hr', hd'']
    exact (map_sub (realCoeff n l κ c r) (g r) (F ((r:ℂ)^2))).symm
  refine ⟨F, hF, ?_⟩
  filter_upwards [heq, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr hr'
  exact (h r (Ioo_subset_Icc_self hr')).trans (congrArg ((r:ℂ)^n • ·) (sub_eq_zero.mp hr))

end Pipeflow
