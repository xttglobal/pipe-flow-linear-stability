/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxisSystem
import Pipeflow.ScalarHeat
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Extraction of the axisymmetric system from a neutral radial mode -/

namespace Pipeflow
open Set
open scoped ContDiff Topology ComplexConjugate

private theorem squareProfileDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun t : ℝ => f (t ^ 2)) (2 * (r : ℂ) * deriv f (r ^ 2)) r := by
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  refine (((contDiff_infty_iff_deriv.mp hf).1 (r ^ 2)).hasDerivAt.scomp r hs).congr_deriv ?_
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem squareProfileDeriv₂ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * (t : ℂ) * deriv f (t ^ 2))
      (2 * deriv f (r ^ 2) + 4 * (r : ℂ) ^ 2 * deriv (deriv f) (r ^ 2)) r := by
  have hd := squareProfileDeriv (contDiff_infty_iff_deriv.mp hf).2 r
  refine (((hasDerivAt_id' r).ofReal_comp.const_mul 2).mul hd).congr_deriv ?_
  rw [Complex.ofReal_one]
  ring

private theorem axialLap {w h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = h (t ^ 2)) (l : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialLap l 0 w r = 4 * (r ^ 2 : ℝ) * deriv (deriv h) (r ^ 2) +
      4 * deriv h (r ^ 2) - (l ^ 2 : ℝ) * h (r ^ 2) := by
  have he : w =ᶠ[𝓝 r] fun t => h (t ^ 2) :=
    Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hw
  have hd : deriv (fun t : ℝ => h (t ^ 2)) = fun t : ℝ => 2 * (t : ℂ) * deriv h (t ^ 2) :=
    funext fun t => (squareProfileDeriv hh t).deriv
  have hrC := Complex.ofReal_ne_zero.mpr hr.1.ne'
  rw [radialLap, he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds, hd,
    (squareProfileDeriv₂ hh r).deriv]
  simp only [Int.cast_zero, zero_pow two_ne_zero, zero_div, zero_add, Complex.ofReal_pow]
  field_simp
  ring

private theorem radialLapAndDiv {u f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t = t * f (t ^ 2)) (l : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv u r + u r / r = 2 * (f (r ^ 2) + (r ^ 2 : ℝ) * deriv f (r ^ 2)) ∧
    radialLap l 0 u r - u r / (r : ℂ) ^ 2 = r * radialOp (l ^ 2) f (r ^ 2) := by
  have he : u =ᶠ[𝓝 r] fun t => t * f (t ^ 2) :=
    Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hu
  have hd : deriv (fun t : ℝ => t * f (t ^ 2)) =
      fun t => f (t ^ 2) + t * (2 * (t : ℂ) * deriv f (t ^ 2)) := by
    funext t
    exact (((hasDerivAt_id' t).ofReal_comp.mul (squareProfileDeriv hf t)).congr_deriv
      (by rw [Complex.ofReal_one, one_mul])).deriv
  have hdd := (squareProfileDeriv hf r).add
    ((hasDerivAt_id' r).ofReal_comp.mul (squareProfileDeriv₂ hf r))
  have hrC := Complex.ofReal_ne_zero.mpr hr.1.ne'
  constructor
  · rw [he.deriv_eq, he.eq_of_nhds, hd, mul_div_cancel_left₀ _ hrC, Complex.ofReal_pow]
    ring
  · rw [radialLap, he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds, hd]
    rw [show deriv (fun t : ℝ => f (t ^ 2) + t * (2 * (t : ℂ) * deriv f (t ^ 2))) r =
      _ from hdd.deriv]
    simp only [radialOp, Int.cast_zero, zero_pow two_ne_zero, zero_div, zero_add,
      Complex.ofReal_one, Complex.ofReal_pow]
    field_simp
    ring

/-- The drift has zero real part, and the extra angular term has favorable sign. -/
private theorem swirlCurrent {R r : ℝ} {z v D : ℂ} (hR : 0 < R) (hz : z.re = 0)
    (he : z * v = (D - v / (r : ℂ) ^ 2) / R) : 0 ≤ (D * star v).re := by
  have h := eq_sub_iff_add_eq.mp ((eq_div_iff (Complex.ofReal_ne_zero.mpr hR.ne')).mp he)
  rw [← h, Complex.star_def, add_mul, mul_right_comm _ (R : ℂ), mul_assoc z,
    div_mul_eq_mul_div, Complex.mul_conj, ← Complex.ofReal_pow, Complex.add_re,
    Complex.re_mul_ofReal, Complex.re_mul_ofReal, hz, zero_mul, zero_mul, zero_add,
    Complex.div_ofReal_re, Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

private theorem extractSystem {R l c : ℝ} {u v w p f h P : ℝ → ℂ} (hR : 0 < R)
    (he : ModeEquations R l 0 (-Complex.I * l * c) u v w p)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t = t * f (t ^ 2))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = h (t ^ 2))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t = P (t ^ 2)) : AxisSystem R l c f h P := by
  obtain ⟨_, _, _, _, hu1, _, hw1, eqs⟩ := he
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  rw [hu 1 h1, Complex.ofReal_one, one_mul, one_pow] at hu1
  rw [hw 1 h1, one_pow] at hw1
  refine ⟨hf, hh, hP, hu1, hw1, ?_⟩
  intro x hx
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ^ 2 = x :=
    ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt' zero_lt_one).mpr
      (by simpa using hx.2)⟩, Real.sq_sqrt hx.1.le⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hep : p =ᶠ[𝓝 r] fun t => P (t ^ 2) :=
    Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hp
  have hRC := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hdiv, hrad⟩ := radialLapAndDiv hf hu l hr
  obtain ⟨hd, hur, _, hwr⟩ := eqs r hr
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hd hur
  refine ⟨?_, ?_, ?_⟩
  · rwa [hdiv, hw r hr'] at hd
  · rw [hrad, hu r hr', hep.deriv_eq, (squareProfileDeriv hP r).deriv] at hur
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne')
    rw [← (eq_div_iff hRC).mp hur]
    simp only [profile, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  · rw [axialLap hh hw l hr, hw r hr', hu r hr', hp r hr'] at hwr
    rw [← (eq_div_iff hRC).mp hwr]
    simp only [profile, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_pow]
    ring

/-- An axisymmetric neutral mode gives a nontrivial radial profile in squared radius. -/
theorem axisExtract {R l c : ℝ} (hR : 0 < R) (hl : 0 < l)
    (he : RadialEigen R l 0 (-Complex.I * l * c)) :
    ∃ f h P, AxisSystem R l c f h P ∧ ∃ x ∈ Ioo (0 : ℝ) 1, f x ≠ 0 := by
  obtain ⟨u, v, w, p, hm, t, ht, hne⟩ := he
  have hm₀ := hm
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨h, hh, hw⟩, ⟨P, hP, hp⟩, _, hv1, _, eqs⟩ := hm
  simp only [zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one, pow_one] at ha' hb'
  simp only [Int.natAbs_zero, pow_zero, one_mul] at hw hp
  let f := fun x => (a x + b x) / 2
  let g := fun x => (a x - b x) / (2 * Complex.I)
  have hf : ContDiff ℝ ∞ f := (ha.add hb).div_const 2
  have hg : ContDiff ℝ ∞ g := (ha.sub hb).div_const _
  have hu (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : u r = r * f (r ^ 2) := by
    dsimp [f]
    rw [← mul_div_assoc, mul_add, ← ha' r hr, ← hb' r hr]
    ring
  have hv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : v r = (r : ℂ) ^ 1 * g (r ^ 2) := by
    dsimp [g]
    rw [pow_one, ← mul_div_assoc, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero),
      mul_sub, ← ha' r hr, ← hb' r hr]
    ring
  have hs := extractSystem hR hm₀ hf hh hP hu hw hp
  refine ⟨f, h, P, hs, ?_⟩
  have hv0 : ∀ r ∈ Ioo (0 : ℝ) 1, v r = 0 := by
    refine scalarHeat hg hv hv1 (sq_nonneg l) ?_
    intro r hr
    have heq := (eqs r hr).2.2.1
    simp only [radialLap, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
      zero_div, zero_add, add_zero, sub_zero] at heq
    rw [Complex.ofReal_pow]
    exact swirlCurrent hR (by simp) heq
  by_contra hzero
  have hu0 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : u r = 0 := by
    have hsq : r ^ 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨pow_pos hr.1 _, (sq_lt_one_iff₀ hr.1.le).mpr hr.2⟩
    have hf0 : f (r ^ 2) = 0 := by
      by_contra hn
      exact hzero ⟨_, hsq, hn⟩
    rw [hu r ⟨hr.1.le, hr.2.le⟩, hf0, mul_zero]
  have hd : deriv u t = 0 := ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hu0)).deriv
  have hw0 := (eqs t ht).1
  simp only [hd, hu0 t ht, hv0 t ht, mul_zero, zero_add, zero_div] at hw0
  have hwt := (mul_eq_zero.mp hw0).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'))
  exact hne.elim (fun hn => hn (hu0 t ht)) fun hn =>
    hn.elim (fun hnv => hnv (hv0 t ht)) fun hnw => hnw hwt

#print axioms axisExtract

end Pipeflow
