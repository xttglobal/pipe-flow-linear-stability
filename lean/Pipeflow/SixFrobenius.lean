/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SixResidue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # The Frobenius solution matching the initial coefficient -/
noncomputable section
namespace Pipeflow.GlobalSix
open Set Filter
open scoped Topology ContDiff

lemma no_resonance {n : ℕ} {l κ c : ℝ} {k : ℕ} (hk : 0 < k) (w : SixState)
    (h : coeff n l κ c 0 w = (k:ℂ) • w) : w = 0 := by
  have hq := coeff_square n l κ c w
  rw [h, map_smul, h] at hq
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkn : (k:ℂ) + n ≠ 0 := by exact_mod_cast (Nat.add_pos_left hk n).ne'
  apply (smul_right_inj (mul_ne_zero hkn hk0)).mp
  rw [smul_zero, ← smul_smul, add_smul, hq, neg_smul, neg_add_cancel]

/-- E. A. Coddington and R. Carlson, *Linear Ordinary Differential Equations*,
Theorem 6.1, pp. 169–171, equations (6.10)–(6.18). The analytic coefficient
B(t) of the Euler system is R + (t−τ)A(t) in the book, with R = B(τ).
The power series factor is expressed by its analytic extension on the
disc of convergence. Its constant term is the chosen eigenvector (6.17). -/
theorem frobenius
    (hCC : ∀ d : ℕ, 1 ≤ d → ∀ τ ρ : ℝ, 0 < ρ →
      ∀ B : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), AnalyticOnNhd ℂ B (Metric.ball (τ:ℂ) ρ) →
      ∀ (μ : ℂ) (v : Fin d → ℂ), v ≠ 0 → B τ v = μ • v →
      (∀ k : ℕ, 0 < k → ∀ w, B τ w = (μ + k) • w → w = 0) →
      ∃ P : ℂ → Fin d → ℂ, AnalyticOnNhd ℂ P (Metric.ball (τ:ℂ) ρ) ∧ P τ = v ∧
        ∀ t : ℝ, 0 < |t-τ| → |t-τ| < ρ →
          ∃ y, HasDerivAt (fun r : ℝ => ((|r-τ|:ℝ):ℂ)^μ • P r) y t ∧
            (t-τ) • y = B t (((|t-τ|:ℝ):ℂ)^μ • P t))
    {n : ℕ} {l κ c : ℝ} (hn : 1 ≤ n) {v : SixState} (hv : coeff n l κ c 0 v = 0) :
    ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧ F 0 = v ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∃ d, HasDerivAt (fun s : ℝ => F ((s:ℂ)^2)) d r ∧
        r • d = (2:ℂ) • coeff n l κ c ((r:ℂ)^2) (F ((r:ℂ)^2)) := by
  by_cases hv0 : v = 0
  · refine ⟨fun _ => 0, analyticAt_const, hv0.symm, Eventually.of_forall fun r =>
      ⟨0, hasDerivAt_const r _, by simp⟩⟩
  obtain ⟨ρ, hρ, hB⟩ := (coeff_analytic hn l κ c).exists_ball_analyticOnNhd
  have hc := hCC 6 (by decide) 0 ρ hρ (coeff n l κ c)
  simp only [Complex.ofReal_zero] at hc
  obtain ⟨F, hF, hF0, hd⟩ := hc hB 0 v hv0 (by rw [zero_smul, hv])
    (fun k hk w hw => no_resonance (n := n) (l := l) (κ := κ) (c := c) hk w (by simpa using hw))
  refine ⟨F, hF 0 (Metric.mem_ball_self hρ), hF0, ?_⟩
  have hrho : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), r^2 < ρ :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simpa using hρ : (0:ℝ)^2 < ρ))
  filter_upwards [hrho.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with r hr hp
  have hpos : 0 < r^2 := pow_pos (show 0 < r from hp) 2
  simp only [sub_zero, Complex.cpow_zero, one_smul] at hd
  obtain ⟨y, hy, he⟩ := hd (r^2) (by rwa [abs_of_pos hpos]) (by rwa [abs_of_pos hpos])
  have hd' := hy.scomp (h := fun x : ℝ => x ^ 2) r (hasDerivAt_pow 2 r)
  refine ⟨(2*r:ℝ) • y, by simpa [Function.comp_def] using hd', ?_⟩
  rw [← Complex.ofReal_pow, ← he, show (2:ℂ) = ((2:ℝ):ℂ) by simp, Complex.coe_smul]
  module

end Pipeflow.GlobalSix
