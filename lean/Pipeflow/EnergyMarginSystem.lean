/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginSeries
import Pipeflow.WaveSystem
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # First-order equations for an energy eigenfield -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set ComplexConjugate
open scoped ContDiff
variable {n : ℕ} {a t r : ℝ} {u v w p f : ℝ → ℂ}

private lemma scalar (hr : 0 < r) (hf : ContDiff ℝ ∞ f) {b c : ℂ}
    (he : t*f r+b = (radialLap a n f r - c/(r:ℂ)^2)/81) :
    euler (euler f) r = ((n:ℂ)^2+81*sigma a t*(r:ℂ)^2)*f r + c + 81*(r:ℂ)^2*b := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have h : 81*(r:ℂ)^2*(t*f r+b) =
      (r:ℂ)^2*deriv (deriv f) r + r*deriv f r - ((n:ℂ)^2+(a:ℂ)^2*r^2)*f r - c := by
    rw [he, radialLap, Int.cast_natCast]
    field_simp
  have hd := ((hasDerivAt_id' r).ofReal_comp.mul
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1 r).hasDerivAt).deriv
  change deriv (euler f) r = _ at hd
  rw [euler,hd,Complex.ofReal_one,sigma]
  linear_combination -h

private lemma euler_sum (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (b : ℂ) :
    euler (fun r => u r+b*v r) = fun r => euler u r+b*euler v r := by
  funext r
  have d := (((contDiff_infty_iff_deriv.mp hu).1 r).hasDerivAt.add
    (((contDiff_infty_iff_deriv.mp hv).1 r).hasDerivAt.const_mul b)).deriv
  change deriv (fun r => u r+b*v r) r = _ at d
  simp only [euler,d]
  ring

private lemma euler_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    euler (fun r => u r-v r) = fun r => euler u r-euler v r := by
  funext r
  rw [euler,deriv_fun_sub ((contDiff_infty_iff_deriv.mp hu).1 r)
    ((contDiff_infty_iff_deriv.mp hv).1 r),mul_sub]
  rfl

private lemma scaled_pressure (hp : ContDiff ℝ ∞ p) (r : ℝ) :
    euler (fun s : ℝ => 81*(s:ℂ)*p s) r = 81*(r:ℂ)*p r + 81*(r:ℂ)^2*deriv p r := by
  have d := ((((hasDerivAt_id' r).ofReal_comp.const_mul (81:ℂ))).mul
    ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt).deriv
  change deriv (fun s : ℝ => 81*(s:ℂ)*p s) r = _ at d
  rw [euler,d,Complex.ofReal_one]
  ring

private lemma helical (h : EnergyEigen a (n:ℤ) t) :
    ∃ x y z P U V W : ℝ → ℂ,
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ P ∧
      ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      x 1 = 0 ∧ y 1 = 0 ∧ z 1 = 0 ∧ V 0 = 0 ∧
      (∃ r ∈ Ioo (0:ℝ) 1, x r ≠ 0 ∨ y r ≠ 0 ∨ z r ≠ 0) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, euler x r = U r + P r ∧ euler y r = V r + P r ∧ euler z r = W r ∧
        U r+V r+2*P r+((n:ℂ)+1)*x r-((n:ℂ)-1)*y r+2*Complex.I*a*r*z r = 0 ∧
        euler U r = (((n:ℂ)+1)^2+81*sigma a t*r^2)*x r-81*(r:ℂ)^3*z r-((n:ℂ)+1)*P r ∧
        euler V r = (((n:ℂ)-1)^2+81*sigma a t*r^2)*y r-81*(r:ℂ)^3*z r+((n:ℂ)-1)*P r ∧
        euler W r = ((n:ℂ)^2+81*sigma a t*r^2)*z r-81*(r:ℂ)^3*(x r+y r)/2+Complex.I*a*r*P r := by
  obtain ⟨u,v,w,p,⟨hu,hv,hw,hu1,hv1,hw1,hdiv⟩,hp,_,_,_,_,hne,he⟩ := h
  let x := fun r => u r + Complex.I*v r
  let y := fun r => u r + -Complex.I*v r
  let P := fun r : ℝ => 81*(r:ℂ)*p r
  have hx : ContDiff ℝ ∞ x := hu.add (contDiff_const.mul hv)
  have hy : ContDiff ℝ ∞ y := hu.add (contDiff_const.mul hv)
  have hP : ContDiff ℝ ∞ P := (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hp
  refine ⟨x,y,w,P,fun r => euler x r-P r,fun r => euler y r-P r,euler w,
    hx,hy,hw,hP,(euler_smooth hx).sub hP,(euler_smooth hy).sub hP,euler_smooth hw,
    by simp [x,hu1,hv1],by simp [y,hu1,hv1],hw1,by simp [euler,P],?_,?_⟩
  · obtain ⟨r,hr,hr'⟩ := hne
    refine ⟨r,hr,?_⟩
    by_contra! hz
    obtain ⟨hx',hy',hw'⟩ := hz
    unfold x at hx'
    unfold y at hy'
    have h₁ : u r = 0 := by linear_combination hx'/2 + hy'/2
    have h₂ : v r = 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hx'/2 - hy'/2
    simp [h₁,h₂,hw'] at hr'
  intro r hr
  have hr' := Complex.ofReal_ne_zero.mpr hr.1.ne'
  obtain ⟨e₁,e₂,e₃⟩ := he r hr
  rw [Int.cast_natCast] at e₁
  have h₁ := scalar (n := n) (a := a) (t := t) (b := -(r:ℂ)*w r + deriv p r)
    (c := u r + 2*(Complex.I*n)*v r) hr.1 hu (by
      rw [← e₁]; ring)
  have h₂ := scalar hr.1 hv e₂
  have h₃ := scalar (n := n) (a := a) (t := t) (b := -(r:ℂ)*u r + Complex.I*a*p r)
    (c := 0) hr.1 hw (by rw [zero_div,sub_zero,← e₃]; ring)
  simp only [Int.cast_natCast] at h₂
  rw [show 81*(r:ℂ)^2*(Complex.I*n*p r/r) = 81*r*Complex.I*n*p r by field_simp] at h₂
  have hd := hdiv r hr
  rw [Int.cast_natCast] at hd
  have hd' : euler u r + (u r + Complex.I*n*v r) + Complex.I*a*r*w r = 0 := by
    rw [euler]
    field_simp at hd
    linear_combination hd
  refine ⟨(sub_add_cancel _ _).symm,(sub_add_cancel _ _).symm,rfl,?_,?_,?_,?_⟩
  · simp only [x,y,euler_sum hu hv]
    linear_combination 2*hd'
  · rw [euler_sub (euler_smooth hx) hP]
    simp only [x,P,euler_sum hu hv,euler_sum (euler_smooth hu) (euler_smooth hv),
      scaled_pressure hp,h₁,h₂]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [euler_sub (euler_smooth hy) hP]
    simp only [y,P,euler_sum hu hv,euler_sum (euler_smooth hu) (euler_smooth hv),
      scaled_pressure hp,h₁,h₂]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [h₃]
    unfold x y P
    ring

private lemma euler_conj (f : ℝ → ℂ) (r : ℝ) :
    euler (fun s => conj (f s)) r = conj (euler f r) := by
  have hd : deriv (fun s => conj (f s)) = fun r => conj (deriv f r) := deriv.star' (f := f)
  rw [euler,euler,hd,map_mul,Complex.conj_ofReal]

/-- Conjugating the field permits direct pairing with the checker's complex columns. -/
lemma system (h : EnergyEigen a (n:ℤ) t) :
    ∃ x y z P U V W : ℝ → ℂ,
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ P ∧
      ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      x 1 = 0 ∧ y 1 = 0 ∧ z 1 = 0 ∧ V 0 = 0 ∧
      (∃ r ∈ Ioo (0:ℝ) 1, x r ≠ 0 ∨ y r ≠ 0 ∨ z r ≠ 0) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, euler x r = U r + P r ∧ euler y r = V r + P r ∧ euler z r = W r ∧
        U r+V r+2*P r+((n:ℂ)+1)*x r-((n:ℂ)-1)*y r-2*Complex.I*a*r*z r = 0 ∧
        euler U r = (((n:ℂ)+1)^2+81*sigma a t*r^2)*x r-81*(r:ℂ)^3*z r-((n:ℂ)+1)*P r ∧
        euler V r = (((n:ℂ)-1)^2+81*sigma a t*r^2)*y r-81*(r:ℂ)^3*z r+((n:ℂ)-1)*P r ∧
        euler W r = ((n:ℂ)^2+81*sigma a t*r^2)*z r-81*(r:ℂ)^3*(x r+y r)/2-Complex.I*a*r*P r := by
  obtain ⟨x,y,z,P,U,V,W,hx,hy,hz,hP,hU,hV,hW,hx1,hy1,hz1,hV0,hne,he⟩ := helical h
  refine ⟨fun r => conj (x r),fun r => conj (y r),fun r => conj (z r),fun r => conj (P r),
    fun r => conj (U r),fun r => conj (V r),fun r => conj (W r),
    Complex.conjCLE.contDiff.fun_comp hx,Complex.conjCLE.contDiff.fun_comp hy,
    Complex.conjCLE.contDiff.fun_comp hz,Complex.conjCLE.contDiff.fun_comp hP,
    Complex.conjCLE.contDiff.fun_comp hU,Complex.conjCLE.contDiff.fun_comp hV,
    Complex.conjCLE.contDiff.fun_comp hW,by simp [hx1],by simp [hy1],by simp [hz1],
    by simp [hV0],?_,?_⟩
  · simpa using hne
  intro r hr
  obtain ⟨e₁,e₂,e₃,ed,e₄,e₅,e₆⟩ := he r hr
  have hd := congrArg (conj : ℂ → ℂ) ed
  simp only [sigma,euler_conj,e₁,e₂,e₃,e₄,e₅,e₆,map_add,map_sub,map_mul,map_div₀,map_pow,
    map_natCast,map_ofNat,map_one,map_zero,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,mul_neg,← sub_eq_add_neg] at hd ⊢
  simp only [and_true,hd]

end Pipeflow.EnergyMargin
