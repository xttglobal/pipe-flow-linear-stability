/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Reflection and complex conjugation of pipe modes -/

namespace Pipeflow

open Complex ComplexConjugate

variable {R α : ℝ} {n : ℤ} {s : ℂ}

private theorem AxisRegular.reverseOrder {f : ℝ → ℂ} (h : AxisRegular n f) :
    AxisRegular (-n) f := by
  simpa only [AxisRegular, Int.natAbs_neg] using h

private theorem AxisRegular.conjugate {f : ℝ → ℂ} (h : AxisRegular n f) :
    AxisRegular (-n) (fun r => conj (f r)) := by
  obtain ⟨g, hg, heq⟩ := h
  refine ⟨fun t => conj (g t), conjCLE.contDiff.fun_comp hg, ?_⟩
  intro r hr
  simp only [heq r hr, map_mul, map_pow, conj_ofReal, Int.natAbs_neg]

private theorem radialLap_reverse (f : ℝ → ℂ) (r : ℝ) :
    radialLap α (-n) f r = radialLap α n f r := by
  simp only [radialLap, Int.cast_neg, neg_sq]

private theorem radialLap_neg (f : ℝ → ℂ) (r : ℝ) :
    radialLap α n (fun t => -f t) r = -radialLap α n f r := by
  simp only [radialLap, deriv.fun_neg', mul_neg, sub_eq_add_neg, neg_add, neg_div', neg_neg]

private theorem deriv_conjugate (f : ℝ → ℂ) :
    deriv (fun t => conj (f t)) = fun r => conj (deriv f r) :=
  deriv.star' (f := f)

private theorem radialLap_conjugate (f : ℝ → ℂ) (r : ℝ) :
    radialLap (-α) (-n) (fun t => conj (f t)) r = conj (radialLap α n f r) := by
  simp only [radialLap, deriv_conjugate, map_sub, map_add, map_div₀, map_mul, map_pow,
    map_intCast, conj_ofReal, Int.cast_neg, ofReal_neg, neg_sq]

/-- Reflection in a meridional plane reverses the azimuthal velocity. -/
private theorem RadialEigen.reflect (hs : RadialEigen R α n s) : RadialEigen R α (-n) s := by
  obtain ⟨u, v, w, p, ⟨hp, hm, hw, hP, hu1, hv1, hw1, he⟩, t, ht, hne⟩ := hs
  refine ⟨u, fun r => -v r, w, p, ⟨?_, ?_, hw.reverseOrder, hP.reverseOrder,
    hu1, neg_eq_zero.mpr hv1, hw1, ?_⟩, t, ht, ?_⟩
  · rw [show -n + 1 = -(n - 1) by omega]
    simpa only [mul_neg, sub_eq_add_neg] using hm.reverseOrder
  · rw [show -n - 1 = -(n + 1) by omega]
    simpa only [mul_neg, sub_neg_eq_add] using hp.reverseOrder
  · intro r hr
    obtain ⟨hd, hu, hv, ha⟩ := he r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Int.cast_neg, mul_neg, neg_mul, neg_neg] using hd
    · simpa only [radialLap_reverse, Int.cast_neg, mul_neg, neg_mul, neg_neg] using hu
    · simpa only [radialLap_reverse, radialLap_neg, Int.cast_neg, mul_neg, neg_mul,
        neg_div', sub_eq_add_neg, neg_add, neg_neg] using congrArg Neg.neg hv
    · simpa only [radialLap_reverse] using ha
  · simpa only [ne_eq, neg_eq_zero] using hne

/-- Complex conjugation reverses both Fourier indices. -/
private theorem RadialEigen.conjugate (hs : RadialEigen R α n s) : RadialEigen R (-α) (-n) (conj s) := by
  obtain ⟨u, v, w, p, ⟨hp, hm, hw, hP, hu1, hv1, hw1, he⟩, t, ht, hne⟩ := hs
  refine ⟨fun r => conj (u r), fun r => conj (v r), fun r => conj (w r),
    fun r => conj (p r), ⟨?_, ?_, hw.conjugate, hP.conjugate, ?_, ?_, ?_, ?_⟩, t, ht, ?_⟩
  · rw [show -n + 1 = -(n - 1) by omega]
    simpa only [map_sub, map_mul, conj_I, neg_mul, sub_neg_eq_add] using hm.conjugate
  · rw [show -n - 1 = -(n + 1) by omega]
    simpa only [map_add, map_mul, conj_I, neg_mul, sub_eq_add_neg] using hp.conjugate
  · simp only [hu1, map_zero]
  · simp only [hv1, map_zero]
  · simp only [hw1, map_zero]
  · intro r hr
    obtain ⟨hd, hu, hv, ha⟩ := he r hr
    simpa only [deriv_conjugate, radialLap_conjugate, map_zero, map_add, map_mul,
      map_div₀, map_pow, map_sub, map_intCast, map_ofNat, conj_ofReal, conj_I, Int.cast_neg,
      ofReal_neg, neg_mul, mul_neg] using
      And.intro (congrArg (conj : ℂ → ℂ) hd) (And.intro (congrArg (conj : ℂ → ℂ) hu)
        (And.intro (congrArg (conj : ℂ → ℂ) hv) (congrArg (conj : ℂ → ℂ) ha)))
  · simpa using hne

private theorem RadialEigen.absOrder (hs : RadialEigen R α n s) : RadialEigen R α |n| s := by
  rcases le_total 0 n with hn | hn
  · rwa [abs_of_nonneg hn]
  · rw [abs_of_nonpos hn]
    exact hs.reflect

/-- The growth rate can be realized with both Fourier indices nonnegative. -/
theorem eigenSymmetry {R α : ℝ} {n : ℤ} {s : ℂ} (hs : RadialEigen R α n s) :
    ∃ z : ℂ, RadialEigen R |α| (n.natAbs : ℤ) z ∧ z.re = s.re := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
    exact ⟨s, hs.absOrder, rfl⟩
  · rw [abs_of_nonpos hα]
    exact ⟨conj s, by simpa only [abs_neg] using hs.conjugate.absOrder, conj_re s⟩

end Pipeflow
