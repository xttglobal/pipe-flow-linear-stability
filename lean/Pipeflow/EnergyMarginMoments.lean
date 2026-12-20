/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginSystem
import Pipeflow.EnergyMarginTelescoping
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Radial moments and boundary values -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set MeasureTheory
open scoped ContDiff

def mom (f : ℝ → ℂ) (j : ℕ) : ℂ := ∫ r in (0:ℝ)..1, (r:ℂ)^j*f r

lemma mom_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ → ℕ) :
    ∃ C : ℝ, ∀ k, ‖mom f (j k)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨C,fun k => ?_⟩
  have hb : ∀ r ∈ uIoc (0:ℝ) 1, ‖(r:ℂ)^(j k)*f r‖ ≤ C := by
    rw [uIoc_of_le zero_le_one]
    intro r hr
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2)).trans
      (hC r ⟨hr.1.le,hr.2⟩)
  simpa [mom] using intervalIntegral.norm_integral_le_of_norm_le_const hb

lemma mom_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    mom (fun r => f r + g r) j = mom f j + mom g j := by
  simp only [mom,mul_add]
  exact intervalIntegral.integral_add
    (((Complex.continuous_ofReal.pow j).mul hf.continuous).intervalIntegrable _ _)
    (((Complex.continuous_ofReal.pow j).mul hg.continuous).intervalIntegrable _ _)

private lemma power {r : ℝ} (m : ℕ) :
    (r:ℂ)*(m*(r:ℂ)^(m-1)) = m*(r:ℂ)^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

/-- Integrate a linear combination of four moments using a primitive
of the form r^m(Af + Bg). This also covers exponent zero at n = 1. -/
lemma boundary {f g u v w p : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (m : ℕ) (A B : ℂ) (i j k l : ℕ) (a b c d : ℂ)
    (h0 : m ≠ 0 ∨ A*f 0+B*g 0 = 0)
    (he : ∀ r ∈ Ioo (0:ℝ) 1,
      (r:ℂ)*(a*((r:ℂ)^i*u r)+b*((r:ℂ)^j*v r)+c*((r:ℂ)^k*w r)+d*((r:ℂ)^l*p r)) =
        (r:ℂ)^m*(A*euler f r+B*euler g r+m*(A*f r+B*g r))) :
    A*f 1+B*g 1 = a*mom u i+b*mom v j+c*mom w k+d*mom p l := by
  let F := fun r : ℝ => (r:ℂ)^m*(A*f r+B*g r)
  have hF : Continuous F := (Complex.continuous_ofReal.pow m).mul
    ((continuous_const.mul hf.continuous).add (continuous_const.mul hg.continuous))
  have hz : F 0 = 0 := by rcases h0 with h | h <;> simp [F,h]
  have hdiff : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt F
      (a*((r:ℂ)^i*u r)+b*((r:ℂ)^j*v r)+c*((r:ℂ)^k*w r)+d*((r:ℂ)^l*p r)) r := by
    intro r hr
    have D := (((hasDerivAt_id' r).ofReal_comp.pow m).mul
      ((((contDiff_infty_iff_deriv.mp hf).1 r).hasDerivAt.const_mul A).add
        (((contDiff_infty_iff_deriv.mp hg).1 r).hasDerivAt.const_mul B)))
    refine D.congr_deriv ?_
    simp only [Pi.add_apply,Pi.pow_apply,Complex.ofReal_one,mul_one]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne')
    rw [he r hr]
    simp only [euler]
    linear_combination (A*f r+B*g r)*power (r := r) m
  have H {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (i : ℕ) (a : ℂ) :
      IntervalIntegrable (fun r : ℝ => a*((r:ℂ)^i*q r)) volume 0 1 :=
    (continuous_const.mul ((Complex.continuous_ofReal.pow i).mul hq.continuous)).intervalIntegrable _ _
  have h₁ := H hu i a
  have h₂ := H hv j b
  have h₃ := H hw k c
  have h₄ := H hp l d
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hF.continuousOn hdiff (((h₁.add h₂).add h₃).add h₄)
  rw [hz,sub_zero,intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂] at h
  simpa only [F,Complex.ofReal_one,one_pow,one_mul,mom,intervalIntegral.integral_const_mul]
    using h.symm

def moments (n : ℕ) (f : ℝ → ℂ) (k : ℕ) : ℂ := mom f (n+2*k)
def axial (n : ℕ) (f : ℝ → ℂ) (k : ℕ) : ℂ := mom f (n+2*k+1)

variable {n : ℕ} {a t : ℝ} {f U P z : ℝ → ℂ}

/-- Testing a transverse component against exponent n+2k+1. -/
lemma transverse (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U)
    (hP : ContDiff ℝ ∞ P) (hz : ContDiff ℝ ∞ z) (hf1 : f 1 = 0)
    (L H : ℂ) (he : ∀ r ∈ Ioo (0:ℝ) 1, euler f r = U r+P r ∧
      euler U r = (L^2+81*sigma a t*r^2)*f r-81*(r:ℂ)^3*z r+H*P r) (k : ℕ) :
    let m := (n:ℂ)+2*k+1
    U 1 = (L^2-m^2)*moments n f k + 81*sigma a t*moments n f (k+1)
      -81*axial n z (k+1)+(H-m)*moments n P k := by
  let j := n+2*k
  let m : ℂ := j+1
  have h := boundary hU hf hf hf hz hP (j+1) 1 (-m) j (j+2) (j+3) j
    (L^2-m^2) (81*sigma a t) (-81) (H-m) (Or.inl (by omega)) (by
      intro r hr
      obtain ⟨e₁,e₂⟩ := he r hr
      rw [e₁,e₂,pow_succ,pow_add,pow_add,Nat.cast_add,Nat.cast_one]
      unfold m
      ring)
  have e : n+2*(k+1) = j+2 := by unfold j; omega
  simp only [moments,axial,e]
  simp only [hf1,mul_zero,add_zero,one_mul] at h
  unfold m j at h
  push_cast at h
  linear_combination h

/-- The lowest azimuthal exponent may be zero. The scaled traction
then vanishes at zero without needing a positive power of r. -/
lemma lowest (hn : 1 ≤ n) (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U)
    (hz : ContDiff ℝ ∞ z) (hf1 : f 1 = 0) (hU0 : U 0 = 0)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, euler f r = U r+P r ∧
      euler U r = (((n:ℂ)-1)^2+81*sigma a t*r^2)*f r-81*(r:ℂ)^3*z r+((n:ℂ)-1)*P r) :
    U 1 = 81*(sigma a t*moments n f 0-axial n z 0) := by
  have h := boundary hU hf hf hz hf hf (n-1) 1 (-((n:ℂ)-1)) n (n+1) n n
    (81*sigma a t) (-81) 0 0 (by
      by_cases hn' : n-1 = 0
      · have en : n = 1 := by omega
        right
        simp [en,hU0]
      · exact Or.inl hn') (by
      intro r hr
      obtain ⟨e₁,e₂⟩ := he r hr
      have eq : (r:ℂ)^n = (r:ℂ)^(n-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hn]
      rw [e₁,e₂,pow_succ,eq,Nat.cast_sub hn,Nat.cast_one]
      ring)
  simp only [moments,axial,mul_zero,add_zero]
  rw [hf1] at h
  linear_combination h

variable {x y W V : ℝ → ℂ}

/-- The axial component contributes twice its wall derivative. -/
lemma axial_moment (hn : 1 ≤ n) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W) (hz1 : z 1 = 0)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, euler z r = W r ∧
      euler W r = ((n:ℂ)^2+81*sigma a t*r^2)*z r-81*(r:ℂ)^3*(x r+y r)/2-Complex.I*a*r*P r)
    (k : ℕ) : 2*W 1 = mz n k (sigma a t) a (moments n x) (moments n y) (axial n z) (moments n P) := by
  let j := n+2*k
  have h := boundary hW hz hz hz (hx.add hy) hP j 2 (-2*j) (n+2*(k-1)+1) (j+1) (j+2) j
    (-8*k*((k:ℂ)+n)) (162*sigma a t) (-81) (-2*Complex.I*a)
    (Or.inl (by unfold j; omega)) (by
      intro r hr
      obtain ⟨e₁,e₂⟩ := he r hr
      rw [e₁,e₂,pow_add _ j 2,pow_succ _ j]
      cases k with
      | zero =>
        unfold j
        push_cast
        simp only [Nat.add_zero]
        ring
      | succ k =>
        rw [Nat.succ_sub_one]
        have eq : j = n+2*k+1+1 := by unfold j; omega
        rw [eq,pow_succ _ (n+2*k+1)]
        push_cast
        ring)
  have e : n+2*(k+1) = j+2 := by unfold j; omega
  simp only [mz,moments,axial,e]
  rw [mom_add hx hy,hz1] at h
  unfold j at h ⊢
  linear_combination h

lemma divergence_moment (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, euler x r+euler y r+
      ((n:ℂ)+1)*x r-((n:ℂ)-1)*y r-2*Complex.I*a*r*z r = 0)
    (k : ℕ) : md n k a (moments n x) (moments n y) (axial n z) = 0 := by
  let j := n+2*k
  have h := boundary hx hy hx hy hz hx (j+1) (1/2) (1/2) j j (j+1) j
    k ((k:ℂ)+n) (Complex.I*a) 0 (Or.inl (by omega)) (by
      intro r hr
      rw [pow_succ]
      unfold j
      push_cast
      linear_combination -(r:ℂ)^(n+2*k)*r/2*he r hr)
  rw [hx1,hy1] at h
  simp only [md,moments,axial]
  unfold j at h
  linear_combination -h

end Pipeflow.EnergyMargin
