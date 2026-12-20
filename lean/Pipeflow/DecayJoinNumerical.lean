/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinHeat
import Pipeflow.DecayJoinDirichlet
import Pipeflow.DecayJoinAxis
import Pipeflow.DecayJoinEnergy

/-! # Forced numerical range bounds, including the singular pressure frequency -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal

private lemma parts {R a : ℝ} {z : ℂ} {u f : DiscVector} {d : Fin 2 → DiscVector} {γ c : ℝ}
    (hR : 0 < R) (hu : u ≠ 0)
    (he : z * ↑(discSize u ^ 2) + I * a * speed u - work u =
      -↑((discSize (d 0) ^ 2 + discSize (d 1) ^ 2 + a^2 * discSize u ^ 2) / R) + load u f)
    (hw : (work u).re ≤ γ * discSize u^2)
    (hd : c * discSize u^2 ≤ discSize (d 0)^2 + discSize (d 1)^2 + a^2*discSize u^2) :
    z.re - γ + c / R ≤ discSize f / discSize u ∧
    |z.im| - |a| - 1 ≤ discSize f / discSize u := by
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im,
    neg_re, neg_im, zero_mul, one_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero] at h₁ h₂
  constructor
  · rw [le_div_iff₀ (discSize_pos hu)]
    apply le_of_mul_le_mul_right _ (discSize_pos hu)
    have hc : (c/R)*discSize u^2 ≤
        (discSize (d 0)^2 + discSize (d 1)^2 + a^2*discSize u^2) / R := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hd hR.le
    linarith only [h₁, hw, hc, (re_le_norm _).trans (load_le u f)]
  · rw [le_div_iff₀ (discSize_pos hu)]
    apply le_of_mul_le_mul_right _ (discSize_pos hu)
    have hl := abs_le.mp ((abs_im_le_norm _).trans (load_le u f))
    have hw' := abs_le.mp ((abs_im_le_norm _).trans (work_le u))
    have hs := mul_le_mul_of_nonneg_left (speed_le u) (abs_nonneg a)
    rw [← abs_mul, abs_le] at hs
    rcases le_total 0 z.im with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [hl.2, hw'.2, hs.1, h₂]
    · rw [abs_of_nonpos hx]
      linarith only [hl.1, hw'.1, hs.2, h₂]

/-- The general bounds remove the high frequencies. The axisymmetric bound
compares directly with the heat spectrum, even when the axial frequency
tends to zero and a uniform bound on the pressure need not hold. -/
lemma numerical {R b : ℝ} (hR : 0 < R)
    (hGreen : ∀ i v w dv (dw : Fin 2 → DiscScalar), DiscD True i v dv →
      (∀ j, DiscD False j w (dw j)) → inner ℂ v (dw i) = -inner ℂ dv w)
    (hscalar : ∀ k (f : DiscScalar) (g : Fin 2 → DiscScalar), f ∈ Graph.angular k →
      (∀ i, DiscD True i f (g i)) → (-b*R)*‖f‖^2 ≤ ‖g 0‖^2 + ‖g 1‖^2) :
    (∀ n, ∀ q ∈ modeResiduals R n,
      q.2.re - 1 + (dissipation q.1.1 n - 578/100) / R ≤ q.1.2 ∧
      |q.2.im| - |q.1.1| - 1 ≤ q.1.2) ∧
    ∀ q ∈ modeResiduals R 0, q.2.re - b - |q.1.1| ≤ q.1.2 := by
  constructor
  · rintro n ⟨⟨a,r⟩,z⟩ ⟨u,f,h,hu,hr⟩
    change r = discSize f / discSize u at hr
    subst r
    obtain ⟨p,d,ht,hd,_,he⟩ := energy hGreen h
    exact parts (γ := 1) hR hu he (by rw [one_mul]; exact (re_le_norm _).trans (work_le _))
      (high_order ht hd a)
  · rintro ⟨⟨a,r⟩,z⟩ ⟨u,f,h,hu,hr⟩
    change r = discSize f / discSize u at hr
    subst r
    obtain ⟨p,d,ht,hd,hdiv,he⟩ := energy hGreen h
    have H := combine ht hd (fun k _ => hscalar k)
    have e := (parts (γ := |a|) (c := -b*R) hR hu he (axis_le hGreen ht hd hdiv)
      (H.trans (le_add_of_nonneg_right (by positivity)))).1
    rw [mul_div_cancel_right₀ _ hR.ne'] at e
    change z.re - b - |a| ≤ discSize f / discSize u
    dsimp only at e
    linarith only [e]

end Pipeflow.DecayWork
