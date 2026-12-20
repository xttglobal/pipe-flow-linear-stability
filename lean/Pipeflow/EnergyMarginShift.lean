/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginForm

/-! # Moving divergence-free fields between neighbouring axial frequencies -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set ComplexConjugate
open scoped ContDiff
variable {a b k d r : ℝ} {n : ℤ} {u v w : ℝ → ℂ}

/-- Change just the azimuthal component. The extra factor r cancels the
inverse radius in the divergence and controls the angular derivative. -/
def shift (k : ℝ) (v w : ℝ → ℂ) (r : ℝ) := v r + (k:ℂ)*((r:ℂ)*w r)

lemma shifted (h : EnergyTrial a n u v w) (hk : (n:ℝ)*k = a-b) :
    EnergyTrial b n u (shift k v w) w := by
  obtain ⟨hu,hv,hw,hu1,hv1,hw1,hd⟩ := h
  refine ⟨hu,hv.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul hw)),hw,hu1,
    by simp [shift,hv1,hw1],hw1,?_⟩
  intro r hr
  have hkr : (n:ℂ)*k = a-b := by exact_mod_cast hk
  have hr' := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have h₁ := hd r hr
  unfold shift
  field_simp at h₁ ⊢
  linear_combination h₁ + Complex.I * r * w r * hkr

private lemma shift_deriv (h : EnergyTrial a n u v w) (k r : ℝ) :
    deriv (shift k v w) r = deriv v r + (k:ℂ)*(w r + (r:ℂ)*deriv w r) := by
  have hv := ((contDiff_infty_iff_deriv.mp h.2.1).1 r).hasDerivAt
  have hw := ((contDiff_infty_iff_deriv.mp h.2.2.1).1 r).hasDerivAt
  have hd := (hv.add (((hasDerivAt_id' r).ofReal_comp.mul hw).const_mul (k:ℂ))).deriv
  simp only [Complex.ofReal_one, one_mul, Pi.mul_apply] at hd
  exact hd

private lemma correction (x y : ℂ) (hk : |k| ≤ d) (hd : d ≤ 1) :
    |Complex.normSq (x + (k:ℂ)*y) - Complex.normSq x| ≤
      d*(Complex.normSq x + 2*Complex.normSq y) := by
  have h₁ := Complex.normSq_nonneg (x+y)
  have h₂ := Complex.normSq_nonneg (x-y)
  rw [Complex.normSq_add] at h₁
  rw [Complex.normSq_sub] at h₂
  have hxy : |2*(x * conj y).re| ≤ Complex.normSq x + Complex.normSq y :=
    abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hc := mul_le_mul hk hxy (abs_nonneg _) ((abs_nonneg _).trans hk)
  rw [← abs_mul] at hc
  have hsq : k*k ≤ d := by
    rw [← sq, ← sq_abs]
    nlinarith only [hk, hd, abs_nonneg k]
  have hq := mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg y)
  have hn := mul_nonneg (mul_self_nonneg k) (Complex.normSq_nonneg y)
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    map_mul, Complex.conj_ofReal, mul_left_comm x, Complex.re_ofReal_mul]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1,hn,hq],
    by linarith only [(abs_le.mp hc).2,hq]⟩

private lemma radial_sq (x : ℂ) (hr : r ∈ Ioo (0:ℝ) 1) :
    Complex.normSq ((r:ℂ)*x) ≤ Complex.normSq x := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (by nlinarith [hr.1,hr.2])

lemma shift_mass (u v w : ℂ) (hk : |k| ≤ d) (hd : d ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    |modeMass u (v + (k:ℂ)*((r:ℂ)*w)) w - modeMass u v w| ≤ 3*d*modeMass u v w := by
  unfold modeMass
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  refine (correction _ _ hk hd).trans ?_
  have ht : Complex.normSq v + 2*Complex.normSq ((r:ℂ)*w) ≤
      3*(Complex.normSq u + Complex.normSq v + Complex.normSq w) := by
    linarith only [radial_sq w hr, Complex.normSq_nonneg u, Complex.normSq_nonneg v,
      Complex.normSq_nonneg w]
  linarith only [mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans hk)]

lemma shift_gradient (h : EnergyTrial a n u v w) (hk : |k| ≤ d) (hd : d ≤ 1)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    modeMass (deriv u r) (deriv (shift k v w) r) (deriv w r) ≤
      (1+5*d)*modeMass (deriv u r) (deriv v r) (deriv w r) + 4*d*modeMass (u r) (v r) (w r) := by
  rw [shift_deriv h]
  have hsq := Complex.normSq_nonneg (w r - (r:ℂ)*deriv w r)
  rw [Complex.normSq_sub] at hsq
  have hs : Complex.normSq (deriv v r) + 2*Complex.normSq (w r + (r:ℂ)*deriv w r) ≤
      5 * modeMass (deriv u r) (deriv v r) (deriv w r) + 4 * modeMass (u r) (v r) (w r) := by
    rw [Complex.normSq_add]
    unfold modeMass
    linarith only [hsq, radial_sq (deriv w r) hr, Complex.normSq_nonneg (u r),
      Complex.normSq_nonneg (v r), Complex.normSq_nonneg (deriv u r),
      Complex.normSq_nonneg (deriv v r), Complex.normSq_nonneg (deriv w r)]
  have he := (abs_le.mp (correction (deriv v r) (w r + (r:ℂ)*deriv w r) hk hd)).2.trans
    (mul_le_mul_of_nonneg_left hs ((abs_nonneg _).trans hk))
  unfold modeMass at he ⊢
  linarith only [he]

lemma shift_angular (u v w : ℂ) (hk : |k| ≤ d) (hd : d ≤ 1)
    (hn : (n:ℝ)^2 ≤ 100) (r : ℝ) :
    angularCost n u (v + (k:ℂ)*((r:ℂ)*w)) w ≤
      (1+5*d)*angularCost n u v w + 202*d*r^2*modeMass u v w := by
  let j := Complex.I * (n:ℂ)
  let z := (r:ℂ)*w
  have hx := (abs_le.mp (correction (j*u-v) (-z) hk hd)).2
  have hy := (abs_le.mp (correction (j*v+u) (j*z) hk hd)).2
  rw [Complex.normSq_neg] at hx
  have hd0 := (abs_nonneg _).trans hk
  have hj : Complex.normSq (j*z) ≤ 100*Complex.normSq z := by
    unfold j
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, one_mul,
      Complex.normSq_intCast]
    exact mul_le_mul_of_nonneg_right (by simpa only [sq] using hn) (Complex.normSq_nonneg _)
  have hz : Complex.normSq z ≤ r^2*modeMass u v w := by
    unfold z modeMass
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) (sq_nonneg _)
  have hm : Complex.normSq (j*u-v) + 2*Complex.normSq z +
      (Complex.normSq (j*v+u) + 2*Complex.normSq (j*z)) ≤
      5*angularCost n u v w + 202*r^2*modeMass u v w := by
    change _ ≤ 5*(Complex.normSq (j*u-v) + Complex.normSq (j*v+u) +
      Complex.normSq (j*w)) + _
    linarith only [hj,hz,Complex.normSq_nonneg (j*u-v),
      Complex.normSq_nonneg (j*v+u),Complex.normSq_nonneg (j*w)]
  have hdm := mul_le_mul_of_nonneg_left hm hd0
  change modeMass (j*u-(v+k*z)) (j*(v+k*z)+u) (j*w) ≤ _
  rw [show j*u-(v+k*z) = j*u-v+k*(-z) by ring,
    show j*(v+k*z)+u = j*v+u+k*(j*z) by ring]
  change _ ≤ (1+5*d)*modeMass (j*u-v) (j*v+u) (j*w) + _
  change _ ≤ d*(5*modeMass (j*u-v) (j*v+u) (j*w)+_) at hdm
  unfold modeMass at hdm ⊢
  linarith only [hx,hy,hdm]

end Pipeflow.EnergyMargin
