/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginShift

/-! # Pointwise comparison of neighbouring Rayleigh forms -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set ComplexConjugate
variable {a b k t d r : ℝ} {n : ℤ} {u v w : ℝ → ℂ}

private lemma shift_potential {M M' P : ℝ}
    (ha : a ∈ Icc (0:ℝ) 9) (hb : b ∈ Icc (0:ℝ) 9) (ht : t ∈ Icc (-1:ℝ) 1)
    (hd : d = |a-b|) (hr : 0 < r) (hm : 0 ≤ M)
    (hm' : |M'-M| ≤ 3*d*M) (hp : P ≤ r*M) :
    b^2*r*M' + 81*(t*r*M'-P) ≤
      (1+5*d)*(a^2*r*M+81*(t*r*M-P)) + 3794*d*(r*M) := by
  have hd0 : 0 ≤ d := hd.symm ▸ abs_nonneg _
  have hab : b^2-a^2 ≤ 18*d := by
    have h₁ : b-a ≤ d := by rw [hd,abs_sub_comm]; exact le_abs_self _
    have h₂ : a+b ≤ 18 := by linarith only [ha.2,hb.2]
    linarith only [mul_le_mul h₁ h₂ (add_nonneg ha.1 hb.1) hd0]
  have hB : |b^2+81*t| ≤ 162 := by
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg b,ht.1]
    · nlinarith only [hb.1,hb.2,ht.2]
  have h₁ := mul_le_mul hB hm' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 162)
  rw [← abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp h₁).2 hr.le
  have h₃ := mul_le_mul_of_nonneg_right hab (mul_nonneg hr.le hm)
  have h₄ := mul_le_mul_of_nonneg_right
    (show -81 ≤ a^2+81*t by linarith only [ht.1,sq_nonneg a])
    (mul_nonneg hd0 (mul_nonneg hr.le hm))
  have h₅ := mul_le_mul_of_nonneg_left hp hd0
  linarith only [h₂,h₃,h₄,h₅,mul_nonneg hd0 (mul_nonneg hr.le hm)]

/-- A uniform comparison on the full range of frequencies used by the checker.
Only a bounded interval of comparison values t is needed. -/
theorem shift_cost (h : EnergyTrial a n u v w)
    (ha : a ∈ Icc (0:ℝ) 9) (hb : b ∈ Icc (0:ℝ) 9) (ht : t ∈ Icc (-1:ℝ) 1)
    (hn : (n:ℝ)^2 ≤ 100) (hk : |k| ≤ |a-b|) (hd : |a-b| ≤ 1)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    energyCost b n t u (shift k v w) w r ≤
      (1+5*|a-b|)*energyCost a n t u v w r + 4000*|a-b| *(r*modeMass (u r) (v r) (w r)) := by
  have h₁ := mul_le_mul_of_nonneg_left (shift_gradient h hk hd hr) hr.1.le
  have h₂ : angularCost n (u r) (shift k v w r) (w r)/r ≤
      (1+5*|a-b|)*(angularCost n (u r) (v r) (w r)/r) +
        202*|a-b| *(r*modeMass (u r) (v r) (w r)) := by
    apply (div_le_div_of_nonneg_right (shift_angular (u r) (v r) (w r) hk hd hn r) hr.1.le).trans
    apply le_of_eq
    have hr0 := hr.1.ne'
    field_simp
  have h₃ := shift_potential (M' := modeMass (u r) (shift k v w r) (w r)) ha hb ht rfl hr.1
    (massNonneg _ _ _) (shift_mass (u r) (v r) (w r) hk hd hr) (production_le (u r) (v r) (w r) hr)
  unfold energyCost viscousCost
  linarith only [h₁,h₂,h₃]

lemma shift_parameter (hn : 1 ≤ (n:ℝ)) (a b : ℝ) :
    (n:ℝ)*((a-b)/n) = a-b ∧ |(a-b)/(n:ℝ)| ≤ |a-b| := by
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn
  constructor
  · field_simp
  · rw [abs_div,abs_of_pos hn']
    exact div_le_self (abs_nonneg _) hn

end Pipeflow.EnergyMargin
