/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginForm

/-! # Energy identity and upper endpoint for the symmetric eigenproblem -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set ComplexConjugate
open scoped ContDiff
variable {a t : ℝ} {n : ℤ} {u v w p : ℝ → ℂ}

-- The pressure cancellation is the same as in Pipeflow/PressureWork.lean.
private theorem weightedComponent {a r : ℝ} {n : ℤ} {f : ℝ → ℂ} {Y c : ℂ}
    (hr : 0 < r) (h : Y = (radialLap a n f r - c / (r : ℂ)^2) / 81) :
    81 * (r:ℂ) * Y = ((r : ℂ) * deriv (deriv f) r + deriv f r) -
      ((n : ℂ)^2 * f r + c) / r - (r : ℂ) * (a : ℂ)^2 * f r := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [h, radialLap]
  field_simp
  ring

private theorem pressureTerms {r d x y z j k : ℂ} (p q : ℂ) (hr : r ≠ 0)
    (hd : d + (x + -(j * y)) / r + -(k * z) = 0) :
    (81 * p + 81 * r * q) * x + 81 * r * p * d =
      81 * r * (q * x + j * p / r * y + k * p * z) := by
  rw [show d = -((x + -(j * y)) / r) + k * z by linear_combination hd]
  field_simp
  ring

private def production (t r : ℝ) (u v w : ℂ) : ℂ :=
  81 * (r:ℂ) * (t * modeMass u v w - r * (w * conj u + u * conj w))

private lemma production_re (t r : ℝ) (u v w : ℂ) :
    (production t r u v w).re = 81 * (t*r*modeMass u v w - 2*r^2*(u*conj w).re) := by
  simp only [production, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, add_zero, sub_zero]
  ring

private lemma pressure {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (h : EnergyTrial a n u v w)
    (hp : ContDiff ℝ ∞ p)
    (h₁ : t * u r - r * w r + deriv p r =
      (radialLap a n u r - (u r + 2 * (Complex.I*n) * v r) / (r:ℂ)^2) / 81)
    (h₂ : t * v r + (Complex.I*n) * p r / r =
      (radialLap a n v r - (v r - 2 * (Complex.I*n) * u r) / (r:ℂ)^2) / 81)
    (h₃ : t * w r - r * u r + Complex.I * a * p r = radialLap a n w r / 81) :
    HasDerivAt (fun s : ℝ => ((81:ℝ):ℂ) * s * p s * conj (u s))
      (second r u + second r v + second r w - (angularCost n (u r) (v r) (w r):ℂ) / r -
        (r:ℂ) * a^2 * modeMass (u r) (v r) (w r) - production t r (u r) (v r) (w r)) r := by
  have e₁ := weightedComponent hr.1 h₁
  have e₂ := weightedComponent hr.1 h₂
  have e₃ := weightedComponent (f := w) (n := n) (a := a) (c := 0) hr.1
    (Y := t * w r - r * u r + Complex.I * a * p r)
    (by simpa only [zero_div, sub_zero] using h₃)
  have hc := congrArg (conj : ℂ → ℂ) (h.2.2.2.2.2.2 r hr)
  simp only [map_add, map_mul, map_div₀, map_intCast, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, map_zero] at hc
  have du : HasDerivAt (fun s => conj (u s)) (conj (deriv u r)) r :=
    ((contDiff_infty_iff_deriv.mp h.1).1 r).hasDerivAt.star
  have dp := ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt
  have dr := (hasDerivAt_id' r).ofReal_comp.const_mul ((81:ℝ):ℂ)
  refine ((dr.mul dp).mul du).congr_deriv ?_
  rw [← angular_eq]
  simp only [Pi.mul_apply, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one, second,
    production, modeMass, Complex.ofReal_add, ← Complex.mul_conj]
  rw [pressureTerms _ _ (Complex.ofReal_ne_zero.mpr hr.1.ne') hc]
  simp only [div_eq_mul_inv] at e₁ e₂ e₃ ⊢
  linear_combination conj (u r) * e₁ + conj (v r) * e₂ + conj (w r) * e₃

private lemma barrier {B : ℝ → ℝ} (hb : DiscBarrier B) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (h : EnergyTrial a n u v w)
    (dp : HasDerivAt (fun s : ℝ => ((81:ℝ):ℂ) * s * p s * conj (u s))
      (second r u + second r v + second r w - (angularCost n (u r) (v r) (w r) : ℂ) / r -
        (r:ℂ) * a^2 * modeMass (u r) (v r) (w r) - production t r (u r) (v r) (w r)) r) :
    ∃ d : ℝ, HasDerivAt (fun x => (modeFlux 81 B u v w p x).re) d r ∧
      (578/100 + 81*(t-1)) * (r * modeMass (u r) (v r) (w r)) ≤ d := by
  obtain ⟨eu,hu,du⟩ := scalarFlux hb h.1 hr
  obtain ⟨ev,hv,dv⟩ := scalarFlux hb h.2.1 hr
  obtain ⟨ew,hw,dw⟩ := scalarFlux hb h.2.2.1 hr
  let M := modeMass (u r) (v r) (w r)
  let A := angularCost n (u r) (v r) (w r)
  let z : ℂ := ((eu+ev+ew+A/r+r*a^2*M : ℝ) : ℂ) + production t r (u r) (v r) (w r)
  have dz : HasDerivAt (modeFlux 81 B u v w p) z r := by
    refine (((du.add dv).add dw).sub dp).congr_deriv ?_
    unfold z A M second
    push_cast
    ring
  refine ⟨z.re, Complex.reCLM.hasFDerivAt.comp_hasDerivAt r dz, ?_⟩
  have hmass : 578/100*r*M ≤ eu+ev+ew := by
    unfold M modeMass
    linarith only [hu,hv,hw]
  have hA : 0 ≤ A/r := div_nonneg (massNonneg _ _ _) hr.1.le
  have ha : 0 ≤ r*a^2*M := mul_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (massNonneg _ _ _)
  unfold z
  rw [Complex.add_re, Complex.ofReal_re, production_re]
  unfold M at *
  linarith only [hmass,hA,ha,production_le (u r) (v r) (w r) hr]

/-- The upper endpoint uses the same disc barrier as for the original equations. -/
theorem balance (he : EnergyEigen a n t) :
    t ≤ 1 - 578/100/81 ∧
    ∃ u v w p, EnergyTrial a n u v w ∧ ContDiff ℝ ∞ p ∧
      (∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt (work 81 u v w p) (energyCost a n t u v w r) r := by
  obtain ⟨u,v,w,p,h,hp,_,_,_,_,hne,heq⟩ := he
  constructor
  · obtain ⟨B,hb⟩ := discBarrier
    obtain ⟨hc,he⟩ := fluxEnds (R := 81) hb h.1 h.2.1 h.2.2.1 hp
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    have hl : 578/100 + 81*(t-1) ≤ 0 := by
      refine fluxUpper (F := fun r => (modeFlux 81 B u v w p r).re)
        (m := fun r => r*modeMass (u r) (v r) (w r))
        (Complex.continuous_re.comp_continuousOn' hc) (congrArg Complex.re he)
        (fun r hr => mul_nonneg hr.1.le (massNonneg _ _ _)) ?_ ?_
      · obtain ⟨r,hr,hne⟩ := hne
        exact ⟨r,hr,mul_pos hr.1 (massPos hne)⟩
      · intro r hr
        obtain ⟨h₁,h₂,h₃⟩ := heq r hr
        exact barrier hb hr h (pressure hr h hp h₁ h₂ h₃)
    linarith
  · refine ⟨u,v,w,p,h,hp,hne,?_⟩
    intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := heq r hr
    simpa only [energyCost,production_re] using (work_deriv h (pressure hr h hp h₁ h₂ h₃))

end Pipeflow.EnergyMargin
