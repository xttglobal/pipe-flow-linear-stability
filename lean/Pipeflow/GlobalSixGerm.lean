/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.GlobalSixTrace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-! # From a radial germ to a germ on the right half-disc -/
noncomputable section
namespace Pipeflow.GlobalSix

open Set Filter
open scoped Topology

lemma open_right : IsOpen {x : ℂ | 0 < x.re} :=
  isOpen_lt continuous_const Complex.continuous_re

open scoped ComplexOrder in
lemma sqrt_sq_real {r : ℝ} (hr : 0 < r) : Complex.sqrt ((r:ℂ)^2) = r := by
  rw [← Complex.ofReal_pow, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sq_nonneg r)),
    Complex.ofReal_re, Real.sqrt_sq hr.le]

/-- Equality at small positive squared radii has an accumulation point in any
right half-disc. The point is chosen away from the boundary at zero. -/
lemma accumulates {f g : ℂ → SixState} {R : ℝ} (hR : 0 < R)
    (h : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), f ((r:ℂ)^2) = g ((r:ℂ)^2)) :
    ∃ z ∈ {x : ℂ | 0 < x.re} ∩ Metric.ball 0 R,
      z ∈ closure ({x | f x = g x} \ {z}) := by
  have hlim : Tendsto (fun t : ℝ => (t:ℂ)^2) (𝓝 0) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.pow 2).tendsto 0
  have hball := hlim.eventually (Metric.ball_mem_nhds _ hR)
  have hneigh := eventually_nhds_nhdsWithin.mpr h
  obtain ⟨r, hr, hrball, he⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0).and
      ((hball.and hneigh).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(r:ℂ)^2, ⟨sq_right hr, hrball⟩, ?_⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)^2) (𝓝[>] r) (𝓝 ((r:ℂ)^2)) :=
    ((Complex.continuous_ofReal.pow 2).tendsto r).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have he' := he.filter_mono (nhdsWithin_mono r (Ioi_subset_Ioi (le_of_lt hr)))
  filter_upwards [he', eventually_mem_nhdsWithin] with t hte htr
  refine ⟨hte, ?_⟩
  change (t:ℂ)^2 ≠ (r:ℂ)^2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Ne, Complex.ofReal_inj]
  exact ((sq_lt_sq₀ (le_of_lt hr) (le_of_lt (lt_trans hr htr))).mpr htr).ne'

lemma complex_germ {n : ℕ} {F q : ℂ → SixState}
    (hF : AnalyticAt ℂ F 0) (hq : DifferentiableOn ℂ q {x : ℂ | 0 < x.re})
    (hg : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), q ((r:ℂ)^2) = (r:ℂ)^n • F ((r:ℂ)^2)) :
    ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x := by
  obtain ⟨R, hR, hFR⟩ := hF.exists_ball_analyticOnNhd
  let G : ℂ → SixState := fun x => (Complex.sqrt x)^n • F x
  let U := {x : ℂ | 0 < x.re} ∩ Metric.ball 0 R
  have hG : AnalyticOnNhd ℂ G U := by
    intro x hx
    have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane x
      (Or.inl hx.1)
    exact (hs.pow n).smul (hFR x hx.2)
  have htrace : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), q ((r:ℂ)^2) = G ((r:ℂ)^2) := by
    filter_upwards [hg, eventually_mem_nhdsWithin] with t ht hpos
    simp only [G, sqrt_sq_real hpos, ht]
  obtain ⟨z, hz, he⟩ := accumulates hR htrace
  have hqU : AnalyticOnNhd ℂ q U := fun x hx => hq.analyticOnNhd open_right x hx.1
  have hU : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 R)).isPreconnected
  have heq := hqU.eqOn_of_preconnected_of_mem_closure hG hU hz he
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR] with x hx hxr
  exact heq (show x ∈ U from ⟨hxr, hx⟩)

lemma axis_continuity {n : ℕ} {F q : ℂ → SixState} (hn : 1 ≤ n)
    (hF : AnalyticAt ℂ F 0) (hzero : q 0 = 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x) :
    ContinuousWithinAt q {x : ℂ | 0 < x.re} 0 := by
  have hs : ContinuousAt Complex.sqrt 0 := Complex.continuousAt_sqrt (Or.inl le_rfl)
  have hG : ContinuousAt (fun x => (Complex.sqrt x)^n • F x) 0 :=
    (hs.pow n).smul hF.continuousAt
  refine hG.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr hg) ?_
  simp [hzero, zero_pow (Nat.ne_of_gt hn)]

end Pipeflow.GlobalSix
