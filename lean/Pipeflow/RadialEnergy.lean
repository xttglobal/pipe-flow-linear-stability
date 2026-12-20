/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DiscBarrier
import Pipeflow.ModeDerivative
import Pipeflow.SmoothModes
import Pipeflow.ImagFlux
import Pipeflow.RealFlux
import Pipeflow.Transverse
import Pipeflow.AxisShear

namespace Pipeflow
open Set
open scoped ComplexConjugate ContDiff

private theorem radialReal {R a b : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} (hR : 0 < R)
    (he : ModeEquations R a n s u v w p) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0)
    (hs : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ G 0 = 0 ∧ G 1 = 0 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ G r ∧
        2 * r^2 * (u r * conj (w r)).re ≤ b * r * modeMass (u r) (v r) (w r) + deriv G r) :
    s.re ≤ b - dissipation a n / R := by
  obtain ⟨B, hb⟩ := discBarrier
  obtain ⟨hc, hend⟩ := modeEnds hb he hu hv hw hp
  refine realFlux hR hc hend hne ?_ hs
  intro r hr
  obtain ⟨d, hd, hl, _⟩ := modeDerivative hR hb he hu hv hw hp hr
  exact ⟨d, hd, hl⟩

/-- In a neutral wave the shear has to do positive work. -/
theorem radialMotion {R a : ℝ} {n : ℤ} {s : ℂ} {u v w p : ℝ → ℂ} (hR : 0 < R)
    (hs : s.re = 0) (he : ModeEquations R a n s u v w p) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0) :
    ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 := by
  by_contra! hz
  have hpos : 0 < dissipation a n := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (lt_max_of_lt_left (by norm_num))
  have h : s.re ≤ 0 - dissipation a n / R := by
    refine radialReal hR he hu hv hw hp hne ⟨fun _ => 0, continuousOn_const, rfl, rfl, ?_⟩
    exact fun r hr => ⟨differentiableAt_const _, by simp [hz r hr]⟩
  exact (sub_neg.mpr (div_pos hpos hR)).not_ge (hs.ge.trans h)

/-- Numerical range from the velocity equations, including angular order zero. -/
theorem radialRange {R a : ℝ} {n : ℤ} {s : ℂ} (hR : 0 < R) (he : RadialEigen R a n s) :
    s.re ≤ 1 - dissipation a n / R ∧ |s.im| ≤ |a| + 1 := by
  obtain ⟨u, v, w, p, hu, hv, hw, hp, hm, hne⟩ := smoothModes he
  constructor
  · refine radialReal hR hm hu hv hw hp hne
      ⟨fun _ => 0, continuousOn_const, rfl, rfl, ?_⟩
    intro r hr
    refine ⟨differentiableAt_const _, ?_⟩
    rw [deriv_const, add_zero, one_mul]
    have hl := mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (shearBound (u r) (v r) (w r) hr)) hr.1.le
    rw [mul_assoc (2*(r:ℂ)), Complex.mul_re, Complex.mul_re, Complex.mul_im] at hl
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero] at hl
    linarith only [hl]
  · obtain ⟨B, hb⟩ := discBarrier
    obtain ⟨hc, hend⟩ := modeEnds hb hm hu hv hw hp
    refine imagFlux hR hc hend hne ?_
    intro r hr
    obtain ⟨d, hd, _, hi⟩ := modeDerivative hR hb hm hu hv hw hp hr
    exact ⟨d, hd, hi⟩

/-- The shear is controlled by the axial frequency in angular order zero. -/
theorem radialSmall {R a : ℝ} {s : ℂ} (hR : 0 < R) (he : RadialEigen R a 0 s) :
    s.re ≤ |a| - 578/100 / R := by
  obtain ⟨u, v, w, p, hu, hv, hw, hp, hm, hne⟩ := smoothModes he
  have hdiv : ∀ r ∈ Ioo (0:ℝ) 1, deriv u r + u r / r + Complex.I * a * w r = 0 := by
    intro r hr
    simpa using (hm.2.2.2.2.2.2.2 r hr).1
  have hl : 578/100 ≤ dissipation a 0 :=
    (le_max_left _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
  apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_right hl hR.le) |a|)
  obtain ⟨G, hc, h0, h1, hd⟩ := axisShear hu hw hdiv
  refine radialReal hR hm hu hv hw hp hne ⟨G, hc, h0, h1, ?_⟩
  intro r hr
  obtain ⟨hg, hle⟩ := hd r hr
  exact ⟨hg, hle.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg
      (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) (mul_nonneg (abs_nonneg _) hr.1.le)) _)⟩

/-- At zero axial frequency the first two equations give a closed dissipative
subsystem. Once that subsystem vanishes, the third component also decays. -/
theorem radialZero {R : ℝ} {n : ℤ} {s : ℂ} (hR : 0 < R) (he : RadialEigen R 0 n s) :
    s.re < 0 := by
  obtain ⟨u, v, w, p, hu, hv, hw, hp, hm, hne⟩ := smoothModes he
  have hpos : 0 < dissipation 0 n := by
    unfold dissipation
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  by_cases ht : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0
  · obtain ⟨B, hb⟩ := discBarrier
    obtain ⟨_, _, _, _, hu1, hv1, _, _⟩ := id hm
    obtain ⟨hc, hend⟩ := fluxEnds (R := R) hb hu hv (contDiff_const (c := (0:ℂ))) hp hu1 hv1 rfl
    have hle : dissipation 0 n + R*s.re ≤ 0 := by
      refine fluxUpper (F := fun r => (modeFlux R B u v (fun _ => 0) p r).re)
        (m := fun r => r * modeMass (u r) (v r) 0)
        (Complex.continuous_re.comp_continuousOn' hc) (congrArg Complex.re hend)
        (fun r hr => mul_nonneg hr.1.le (massNonneg _ _ _)) ?_ ?_
      · obtain ⟨r, hr, hn⟩ := ht
        exact ⟨r, hr, mul_pos hr.1 (massPos (hn.imp_right Or.inl))⟩
      · intro r hr
        obtain ⟨d, hd, hl⟩ := transverseDerivative hR hb hm hu hv hp hr
        exact ⟨d.re, Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd, hl⟩
    by_contra! hs
    exact (add_pos_of_pos_of_nonneg hpos (mul_nonneg hR.le hs)).not_ge hle
  · apply lt_of_le_of_lt _ (sub_neg.mpr (div_pos hpos hR))
    refine radialReal hR hm hu hv hw hp hne ⟨fun _ => 0, continuousOn_const, rfl, rfl, ?_⟩
    intro r hr
    have hz : u r = 0 := of_not_not fun hn => ht ⟨r, hr, Or.inl hn⟩
    exact ⟨differentiableAt_const _, by simp [hz]⟩

end Pipeflow
