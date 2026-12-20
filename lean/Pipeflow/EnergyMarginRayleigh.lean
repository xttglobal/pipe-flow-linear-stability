/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginBalance
import Pipeflow.EnergyMarginEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Comparing a trial field to the symmetric maximum -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set MeasureTheory ComplexConjugate
open scoped ContDiff
variable {a b t R : ℝ} {n : ℤ} {u v w p : ℝ → ℂ}

private lemma smooth_work (R : ℝ) (h : EnergyTrial a n u v w) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (work R u v w p) := by
  have hc (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (energyFlux (fun _ => 0) f) :=
    ((Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hf).2).sub
      (contDiff_const.mul hf)).mul (Complex.conjCLE.contDiff.fun_comp hf)
  exact Complex.reCLM.contDiff.fun_comp ((((hc u h.1).add (hc v h.2.1)).add (hc w h.2.2.1)).sub
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul hp).mul
      (Complex.conjCLE.contDiff.fun_comp h.1)))

private lemma mass_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun r => modeMass (u r) (v r) (w r)) :=
  ((Complex.continuous_normSq.comp hu).add (Complex.continuous_normSq.comp hv)).add
    (Complex.continuous_normSq.comp hw)

/-- A continuous upper bound gives integrability up to the axis. -/
private lemma integrable_cost (h : EnergyTrial a n u v w) {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, energyCost a n t u v w r ≤ g r) :
    IntervalIntegrable (energyCost a n t u v w) volume 0 1 := by
  let lo (r : ℝ) := 81 * (t*r*modeMass (u r) (v r) (w r) - 2*r^2*(u r*conj (w r)).re)
  have hu := h.1.continuous
  have hv := h.2.1.continuous
  have hw := h.2.2.1.continuous
  have hm := mass_continuous hu hv hw
  have hlo : Continuous lo :=
    continuous_const.mul (((continuous_const.mul continuous_id').mul hm).sub
      ((continuous_const.mul (continuous_id'.pow 2)).mul
        (Complex.continuous_re.comp (hu.mul (Complex.continuous_conj.comp hw)))))
  have ha : Continuous (fun r => angularCost n (u r) (v r) (w r)) :=
    mass_continuous ((continuous_const.mul hu).sub hv) ((continuous_const.mul hv).add hu)
      (continuous_const.mul hw)
  have hd := mass_continuous (contDiff_infty_iff_deriv.mp h.1).2.continuous
    (contDiff_infty_iff_deriv.mp h.2.1).2.continuous (contDiff_infty_iff_deriv.mp h.2.2.1).2.continuous
  have hc : Measurable (energyCost a n t u v w) :=
    ((((continuous_id'.mul hd).measurable.add (ha.measurable.div measurable_id)).add
      ((continuous_const.mul continuous_id').mul hm).measurable).add hlo.measurable)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine integrable_of_le_of_le hc.aestronglyMeasurable ?_ ?_
    ((hlo.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    ((hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      le_add_of_nonneg_left (viscous_nonneg a n u v w hr.1.le)
  · exact (ae_restrict_mem measurableSet_Ioo).mono he

/-- Integrating the pointwise comparison against a nonzero mode forces
the coefficient of the squared mass to be nonpositive. -/
lemma compare_cost {x y z : ℝ → ℂ} {F : ℝ → ℝ} {K : ℝ}
    (h : EnergyTrial a n u v w) (hp : ContDiff ℝ ∞ p)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0)
    (ht : EnergyTrial b n x y z)
    (hmax : IntervalIntegrable (energyCost b n t x y z) volume 0 1 →
      0 ≤ ∫ r in (0:ℝ)..1, energyCost b n t x y z r)
    (hF : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt (work R u v w p) (F r) r)
    (c : ℝ) (he : ∀ r ∈ Ioo (0:ℝ) 1,
      energyCost b n t x y z r ≤ c*F r - K*(r*modeMass (u r) (v r) (w r))) :
    K ≤ 0 := by
  let m := fun r => r*modeMass (u r) (v r) (w r)
  have hm : Continuous m := continuous_id'.mul
    (mass_continuous h.1.continuous h.2.1.continuous h.2.2.1.continuous)
  have hpos : 0 < ∫ r in (0:ℝ)..1, m r := by
    obtain ⟨r,hr,hv⟩ := hne
    exact intervalIntegral.integral_pos zero_lt_one hm.continuousOn
      (fun r hr => mul_nonneg hr.1.le (massNonneg _ _ _))
      ⟨r,Ioo_subset_Icc_self hr,mul_pos hr.1 (massPos hv)⟩
  obtain ⟨hD,hC⟩ := contDiff_infty_iff_deriv.mp (smooth_work R h hp)
  let g (r : ℝ) := c * deriv (work R u v w p) r - K*m r
  have hg : Continuous g :=
    (continuous_const.mul hC.continuous).sub (continuous_const.mul hm)
  have hle : ∀ r ∈ Ioo (0:ℝ) 1, energyCost b n t x y z r ≤ g r := by
    intro r hr
    unfold g
    rw [(hF r hr).deriv]
    exact he r hr
  have hi := integrable_cost ht hg hle
  have hl := (hmax hi).trans (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    hi (hg.intervalIntegrable 0 1) hle)
  unfold g at hl
  rw [intervalIntegral.integral_sub (f := fun r => c * deriv (work R u v w p) r)
      (g := fun r => K*m r) ((continuous_const.mul hC.continuous).intervalIntegrable 0 1)
      ((continuous_const.mul hm).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun r _ => hD r) (hC.continuous.intervalIntegrable 0 1),
    (work_ends R h hp).2, sub_self, mul_zero, zero_sub, neg_nonneg] at hl
  exact nonpos_of_mul_nonpos_left hl hpos

/-- A Rayleigh bound at 81 applies at every smaller positive Reynolds number. -/
theorem flow_comparison {s : ℂ} (hR : 0 < R) (h81 : R ≤ 81) (he : RadialEigen R a n s)
    (hmax : ∀ u v w, EnergyTrial a n u v w →
      IntervalIntegrable (energyCost a n t u v w) volume 0 1 →
      0 ≤ ∫ r in (0:ℝ)..1, energyCost a n t u v w r) : s.re ≤ t := by
  obtain ⟨u,v,w,p,hu,hv,hw,hp,hm,hne⟩ := smoothModes he
  have h : EnergyTrial a n u v w := ⟨hu,hv,hw,hm.2.2.2.2.1,hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, fun r hr => (hm.2.2.2.2.2.2.2 r hr).1⟩
  have hl : 81 * (s.re-t) ≤ 0 := by
    refine compare_cost h hp hne h (hmax u v w h) (fun _ hr => flow_work hR hm h hp hr) (81/R) ?_
    intro r hr
    have hv := mul_le_mul_of_nonneg_right ((one_le_div hR).mpr h81)
      (viscous_nonneg a n u v w hr.1.le)
    unfold energyCost
    rw [mul_add (81/R), ← mul_assoc (81/R) R, div_mul_cancel₀ _ hR.ne']
    linarith only [hv]
  linarith

end Pipeflow.EnergyMargin
