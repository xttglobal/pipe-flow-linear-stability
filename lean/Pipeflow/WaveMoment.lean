/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WeightedQuadratic
import Pipeflow.FluxMaximum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration in the Euler coordinate

A continuous density with respect to dr accounts for the apparent singularity
of dr/r. A flux used in a comparison need only be differentiable in the interior. -/
noncomputable section
namespace Pipeflow
open Set MeasureTheory

def Moment (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ (∀ r ∈ Ioo (0:ℝ) 1, r * g r = f r) ∧
    (∫ r in (0:ℝ)..1, g r) = a

namespace Moment
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem exists_of_zero (hf : Continuous f) (hd : DifferentiableAt ℝ f 0) (hz : f 0 = 0) :
    ∃ a, Moment f a := by
  refine ⟨_, dslope f 0, continuous_iff_continuousAt.mpr ?_, fun r _ => ?_, rfl⟩
  · intro r
    rcases eq_or_ne r 0 with rfl | h
    · exact continuousAt_dslope_same.mpr hd
    · exact (continuousAt_dslope_of_ne h).mpr hf.continuousAt
  · simpa only [sub_zero, hz, smul_eq_mul] using sub_smul_dslope f 0 r

theorem zero : Moment (fun _ => 0) 0 :=
  ⟨fun _ => 0, continuous_const, fun _ _ => mul_zero _, by simp⟩

theorem add (hf : Moment f a) (hg : Moment g b) :
    Moment (fun r => f r + g r) (a+b) := by
  obtain ⟨u, hu, eu, rfl⟩ := hf
  obtain ⟨v, hv, ev, rfl⟩ := hg
  refine ⟨_, hu.add hv, fun r hr => ?_, intervalIntegral.integral_add
    (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)⟩
  exact (mul_add r (u r) (v r)).trans (congrArg₂ (· + ·) (eu r hr) (ev r hr))

theorem mul (hf : Moment f a) (k : ℝ) : Moment (fun r => k*f r) (k*a) := by
  obtain ⟨u, hu, eu, rfl⟩ := hf
  refine ⟨_, continuous_const.mul hu, fun r hr => ?_, intervalIntegral.integral_const_mul k u⟩
  exact (mul_left_comm r k (u r)).trans (congrArg (k*·) (eu r hr))

theorem mono (hf : Moment f a) (hg : Moment g b)
    (h : ∀ r ∈ Ioo (0:ℝ) 1, f r ≤ g r) : a ≤ b := by
  obtain ⟨u, hu, eu, rfl⟩ := hf
  obtain ⟨v, hv, ev, rfl⟩ := hg
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hu.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _) fun r hr => (mul_le_mul_iff_right₀ hr.1).mp ?_
  rw [eu r hr, ev r hr]
  exact h r hr

theorem nonneg (hf : Moment f a) (h : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ f r) : 0 ≤ a :=
  zero.mono hf h

theorem primitive (hf : Moment f a) : ∃ F : ℝ → ℝ, Continuous F ∧ F 0 = 0 ∧ F 1 = a ∧
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt F d r ∧ r*d = f r := by
  obtain ⟨u, hu, eu, rfl⟩ := hf
  refine ⟨fun t => ∫ r in (0:ℝ)..t, u r,
    (intervalIntegral.differentiable_integral_of_continuous hu).continuous,
    by simp, rfl, fun r hr => ⟨u r, ?_, eu r hr⟩⟩
  exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
    hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

theorem pos (hf : Moment f a) (h : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ f r)
    (hp : ∃ r ∈ Ioo (0:ℝ) 1, 0 < f r) : 0 < a := by
  refine lt_of_le_of_ne (hf.nonneg h) fun ha => ?_
  obtain ⟨F, hc, h0, h1, hd⟩ := hf.primitive
  obtain ⟨r, hr, hpos⟩ := hp
  obtain ⟨d, hder, he⟩ := hd r hr
  have hflat : d = 0 := by
    refine fluxFlat hc.continuousOn (h0.trans (ha.trans h1.symm)) ?_ hr hder
    intro t ht
    obtain ⟨v, hv, ev⟩ := hd t ht
    exact ⟨v, hv, nonneg_of_mul_nonneg_right ((h t ht).trans_eq ev.symm) ht.1⟩
  rw [← he, hflat, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Integrate an inequality up to a vanishing boundary term. -/
theorem flux (hf : Moment f a) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt F d r ∧ f r ≤ r*d) : a ≤ 0 := by
  obtain ⟨G, hg, h0, h1, hG⟩ := hf.primitive
  have hm : MonotoneOn (fun r => F r - G r) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.sub hg.continuousOn) <;>
      rw [interior_Icc]
    · intro t ht
      obtain ⟨v, hv, _⟩ := hd t ht
      obtain ⟨u, hu, _⟩ := hG t ht
      exact (hv.sub hu).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v, hv, hle⟩ := hd t ht
      obtain ⟨u, hu, eu⟩ := hG t ht
      rw [(hv.sub hu).deriv, sub_nonneg]
      exact (mul_le_mul_iff_right₀ ht.1).mp (eu.le.trans hle)
  have e := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [he, h0, h1] using e

theorem le_by_flux (hf : Moment f a) (hg : Moment g b) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt F d r ∧ f r ≤ g r + r*d) : a ≤ b := by
  have hh := (hf.add (hg.mul (-1))).flux hc he (by
    intro t ht
    obtain ⟨d, h, hle⟩ := hd t ht
    refine ⟨d, h, ?_⟩
    linarith only [hle])
  linarith only [hh]

theorem congr (hf : Moment f a) (h : ∀ r ∈ Ioo (0:ℝ) 1, f r = g r) : Moment g a := by
  obtain ⟨u, hu, he, he'⟩ := hf
  exact ⟨u, hu, fun r hr => (he r hr).trans (h r hr), he'⟩

theorem cross (hf : Moment f a) (hg : Moment g b)
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ f r) (hq : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ g r) :
    ∃ c, Moment (fun r => Real.sqrt (f r * g r)) c ∧ c ≤ Real.sqrt a * Real.sqrt b := by
  have hex : ∃ c, Moment (fun r => Real.sqrt (f r * g r)) c := by
    obtain ⟨u, hu, eu, _⟩ := hf
    obtain ⟨v, hv, ev, _⟩ := hg
    refine ⟨_, _, (hu.mul hv).sqrt, fun r hr => ?_, rfl⟩
    dsimp only
    rw [← eu r hr, ← ev r hr, mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hr.1.le]
    rfl
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, disc (hf.nonneg hp) (hg.nonneg hq) fun t _ =>
    (hc.mul (2*t)).mono ((hf.mul (t^2)).add hg) ?_⟩
  intro r hr
  simpa only [one_pow, one_mul] using amgm_w (a := 1) (b := 1) (t := t)
    (hp r hr) (hq r hr) (Real.sq_sqrt (mul_nonneg (hp r hr) (hq r hr))).le

end Moment
#print axioms Moment.flux
#print axioms Moment.cross
end Pipeflow
