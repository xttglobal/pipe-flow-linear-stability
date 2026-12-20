/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginForm
import Pipeflow.Symmetry

/-! # Reflection and complex conjugation for the energy eigenproblem

The axis and Laplacian identities follow the mode argument in Pipeflow/Symmetry.lean.
-/

namespace Pipeflow

open Complex ComplexConjugate

variable {a t : ℝ} {n : ℤ}

namespace EnergyEigen

private theorem axisNeg {f : ℝ → ℂ} (h : AxisRegular n f) : AxisRegular (-n) f := by
  simpa only [AxisRegular, Int.natAbs_neg] using h

private theorem axisConj {f : ℝ → ℂ} (h : AxisRegular n f) :
    AxisRegular (-n) (fun r => conj (f r)) := by
  obtain ⟨g, hg, heq⟩ := h
  refine ⟨fun x => conj (g x), conjCLE.contDiff.fun_comp hg, ?_⟩
  intro r hr
  simp only [heq r hr, map_mul, map_pow, conj_ofReal, Int.natAbs_neg]

private theorem lapReflect (f : ℝ → ℂ) (r : ℝ) :
    radialLap a (-n) f r = radialLap a n f r := by
  simp only [radialLap, Int.cast_neg, neg_sq]

private theorem lapNeg (f : ℝ → ℂ) (r : ℝ) :
    radialLap a n (fun x => -f x) r = -radialLap a n f r := by
  simp only [radialLap, deriv.fun_neg', mul_neg, sub_eq_add_neg, neg_add, neg_div', neg_neg]

private theorem derivConj (f : ℝ → ℂ) :
    deriv (fun x => conj (f x)) = fun r => conj (deriv f r) :=
  deriv.star' (f := f)

private theorem lapConj (f : ℝ → ℂ) (r : ℝ) :
    radialLap (-a) (-n) (fun x => conj (f x)) r = conj (radialLap a n f r) := by
  simp only [radialLap, derivConj, map_sub, map_add, map_div₀, map_mul, map_pow,
    map_intCast, conj_ofReal, Int.cast_neg, ofReal_neg, neg_sq]

/-- Reflection in a meridional plane changes the sign of the azimuthal velocity. -/
private theorem reflect (h : EnergyEigen a n t) : EnergyEigen a (-n) t := by
  obtain ⟨u, v, w, p, ⟨hu, hv, hw, hu1, hv1, hw1, hd⟩, hp,
    hplus, hminus, haw, hap, ⟨x, hx, hne⟩, he⟩ := h
  refine ⟨u, fun r => -v r, w, p, ⟨hu, hv.neg, hw, hu1, neg_eq_zero.mpr hv1, hw1, ?_⟩,
    hp, ?_, ?_, axisNeg haw, axisNeg hap, ⟨x, hx, ?_⟩, ?_⟩
  · intro r hr
    simpa only [Int.cast_neg, mul_neg, neg_mul, neg_neg] using hd r hr
  · rw [show -n + 1 = -(n - 1) by omega]
    simpa only [mul_neg, sub_eq_add_neg] using axisNeg hminus
  · rw [show -n - 1 = -(n + 1) by omega]
    simpa only [mul_neg, sub_neg_eq_add] using axisNeg hplus
  · simpa only [ne_eq, neg_eq_zero] using hne
  · intro r hr
    obtain ⟨hu', hv', hw'⟩ := he r hr
    refine ⟨?_, ?_, ?_⟩
    · simpa only [lapReflect, Int.cast_neg, mul_neg, neg_mul, neg_neg] using hu'
    · simpa only [lapReflect, lapNeg, Int.cast_neg, mul_neg, neg_mul,
        neg_div', sub_eq_add_neg, neg_add, neg_neg] using congrArg Neg.neg hv'
    · simpa only [lapReflect] using hw'

/-- Conjugation reverses both indices and preserves the real production terms. -/
private theorem conjugate (h : EnergyEigen a n t) : EnergyEigen (-a) (-n) t := by
  obtain ⟨u, v, w, p, ⟨hu, hv, hw, hu1, hv1, hw1, hd⟩, hp,
    hplus, hminus, haw, hap, ⟨x, hx, hne⟩, he⟩ := h
  refine ⟨fun r => conj (u r), fun r => conj (v r), fun r => conj (w r), fun r => conj (p r),
    ⟨conjCLE.contDiff.fun_comp hu, conjCLE.contDiff.fun_comp hv, conjCLE.contDiff.fun_comp hw,
      ?_, ?_, ?_, ?_⟩, conjCLE.contDiff.fun_comp hp, ?_, ?_, axisConj haw, axisConj hap,
    ⟨x, hx, ?_⟩, ?_⟩
  · simp only [hu1, map_zero]
  · simp only [hv1, map_zero]
  · simp only [hw1, map_zero]
  · intro r hr
    simpa only [derivConj, map_zero, map_add, map_mul, map_div₀, map_intCast, conj_ofReal,
      conj_I, Int.cast_neg, ofReal_neg, neg_mul, mul_neg] using congrArg (conj : ℂ → ℂ) (hd r hr)
  · rw [show -n + 1 = -(n - 1) by omega]
    simpa only [map_sub, map_mul, conj_I, neg_mul, sub_neg_eq_add] using axisConj hminus
  · rw [show -n - 1 = -(n + 1) by omega]
    simpa only [map_add, map_mul, conj_I, neg_mul, sub_eq_add_neg] using axisConj hplus
  · simpa using hne
  · intro r hr
    obtain ⟨hu', hv', hw'⟩ := he r hr
    simpa only [derivConj, lapConj, map_add, map_mul, map_div₀, map_pow, map_sub,
      map_intCast, map_ofNat, conj_ofReal, conj_I, Int.cast_neg, ofReal_neg, neg_mul, mul_neg]
      using And.intro (congrArg (conj : ℂ → ℂ) hu')
        (And.intro (congrArg (conj : ℂ → ℂ) hv') (congrArg (conj : ℂ → ℂ) hw'))

private theorem absOrder (h : EnergyEigen a n t) : EnergyEigen a |n| t := by
  rcases le_total 0 n with hn | hn
  · rwa [abs_of_nonneg hn]
  · rw [abs_of_nonpos hn]
    exact h.reflect

end EnergyEigen

/-- The same energy eigenvalue occurs with both Fourier indices nonnegative. -/
theorem energySymmetry {a t : ℝ} {n : ℤ} (h : EnergyEigen a n t) :
    EnergyEigen |a| (n.natAbs : ℤ) t := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact h.absOrder
  · rw [abs_of_nonpos ha]
    simpa only [abs_neg] using h.conjugate.absOrder

end Pipeflow
