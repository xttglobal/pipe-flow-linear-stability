/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginSystem
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases

/-! # Uniqueness from the wall for the energy system -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set
open scoped ContDiff
variable {n : ℕ} {a t : ℝ}

private abbrev State := Fin 6 → ℂ

/-- Pressure eliminated by the divergence constraint. -/
private def pressure (n : ℕ) (a r : ℝ) (u : State) : ℂ :=
  -(u 3+u 4+((n:ℂ)+1)*u 0-((n:ℂ)-1)*u 1-2*Complex.I*a*r*u 2)/2

private def rhs (n : ℕ) (a t r : ℝ) (u : State) : State :=
  let p := pressure n a r u
  ![u 3+p, u 4+p, u 5,
    (((n:ℂ)+1)^2+81*sigma a t*r^2)*u 0-81*(r:ℂ)^3*u 2-((n:ℂ)+1)*p,
    (((n:ℂ)-1)^2+81*sigma a t*r^2)*u 1-81*(r:ℂ)^3*u 2+((n:ℂ)-1)*p,
    ((n:ℂ)^2+81*sigma a t*r^2)*u 2-81*(r:ℂ)^3*(u 0+u 1)/2-Complex.I*a*r*p]

private lemma rhs_cont (n : ℕ) (a t : ℝ) :
    Continuous (fun z : ℝ × State => rhs n a t z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rhs,pressure] <;> fun_prop

private lemma rhs_smul (n : ℕ) (a t r : ℝ) (c : ℂ) (u : State) :
    rhs n a t r (c • u) = c • rhs n a t r u := by
  ext i
  fin_cases i <;> simp [rhs,pressure] <;> ring

private lemma rhs_bound (n : ℕ) (a t : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc (0:ℝ) 1, ∀ u, ‖rhs n a t r u‖ ≤ C*‖u‖ := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : State) 1)).exists_bound_of_continuousOn (rhs_cont n a t).continuousOn
  refine ⟨C,?_⟩
  intro r hr u
  by_cases hu : u = 0
  · have eq := rhs_smul n a t r 0 u
    simp only [zero_smul] at eq
    simp [hu,eq]
  have h := hC (r, (‖u‖:ℂ)⁻¹ • u) ⟨hr, by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_eq (norm_smul_inv_norm (𝕜 := ℂ) hu)⟩
  dsimp only at h
  rw [rhs_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hu),mul_comm ‖u‖] at h
  exact h

private lemma propagate {Y D : ℝ → State} (hD : Continuous D)
    (hd : ∀ r, HasDerivAt Y (D r) r)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, (r:ℂ) • D r = rhs n a t r (Y r))
    (h1 : Y 1 = 0) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Y r = 0 := by
  have hY : Continuous Y := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have hi : EqOn (fun r : ℝ => (r:ℂ) • D r) (fun r => rhs n a t r (Y r)) (Ioo (0:ℝ) 1) :=
    fun _ hx => he _ hx
  have hc := hi.closure (Complex.continuous_ofReal.smul hD)
    ((rhs_cont n a t).comp (continuous_id.prodMk hY))
  rw [closure_Ioo zero_ne_one] at hc
  obtain ⟨C,hC⟩ := rhs_bound n a t
  have h : Y (1-(1-r)) = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun x => Y (1-x)) (f' := fun x => -D (1-x)) (K := C/r)
      (hY.comp (continuous_const.sub continuous_id)).continuousOn ?_ ?_ ?_
      (1-r) ⟨sub_nonneg.mpr hr.2.le,le_rfl⟩
    · intro x _
      have H := (hd (1-x)).scomp x ((hasDerivAt_id' x).const_sub 1)
      simpa only [neg_smul,one_smul,Function.comp_def] using H.hasDerivWithinAt (s := Ici x)
    · simpa using h1
    · intro x hx
      have hm : r ≤ 1-x := by linarith only [hx.2]
      have hs : 1-x ∈ Icc (0:ℝ) 1 := ⟨hr.1.le.trans hm,sub_le_self _ hx.1⟩
      have h' := hC (1-x) hs (Y (1-x))
      have eq : ((1-x:ℝ):ℂ) • D (1-x) = rhs n a t (1-x) (Y (1-x)) := hc hs
      rw [← eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.1] at h'
      rw [norm_neg,div_mul_eq_mul_div,le_div_iff₀ hr.1,mul_comm]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans h'
  simpa using h

/-- Nontriviality of the wall traction follows by backward uniqueness
on each closed interval separated from the singular endpoint. -/
lemma traction {x y z P U V W : ℝ → ℂ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hx1 : x 1 = 0) (hy1 : y 1 = 0) (hz1 : z 1 = 0)
    (hne : ∃ r ∈ Ioo (0:ℝ) 1, x r ≠ 0 ∨ y r ≠ 0 ∨ z r ≠ 0)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, euler x r = U r + P r ∧ euler y r = V r + P r ∧ euler z r = W r ∧
        U r+V r+2*P r+((n:ℂ)+1)*x r-((n:ℂ)-1)*y r-2*Complex.I*a*r*z r = 0 ∧
        euler U r = (((n:ℂ)+1)^2+81*sigma a t*r^2)*x r-81*(r:ℂ)^3*z r-((n:ℂ)+1)*P r ∧
        euler V r = (((n:ℂ)-1)^2+81*sigma a t*r^2)*y r-81*(r:ℂ)^3*z r+((n:ℂ)-1)*P r ∧
        euler W r = ((n:ℂ)^2+81*sigma a t*r^2)*z r-81*(r:ℂ)^3*(x r+y r)/2-Complex.I*a*r*P r) :
    (![U 1,V 1,2*W 1] : Fin 3 → ℂ) ≠ 0 := by
  let F : Fin 6 → ℝ → ℂ := ![x,y,z,U,V,W]
  let Y : ℝ → State := fun r i => F i r
  let D : ℝ → State := fun r i => deriv (F i) r
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := by
    intro i
    fin_cases i <;> simp [F,hx,hy,hz,hU,hV,hW]
  have hD : Continuous D := continuous_pi fun i =>
    (contDiff_infty_iff_deriv.mp (hF i)).2.continuous
  have hd : ∀ r, HasDerivAt Y (D r) r := fun r => hasDerivAt_pi.mpr fun i =>
    ((contDiff_infty_iff_deriv.mp (hF i)).1 r).hasDerivAt
  have eq : ∀ r ∈ Ioo (0:ℝ) 1, (r:ℂ) • D r = rhs n a t r (Y r) := by
    intro r hr
    obtain ⟨e₁,e₂,e₃,ed,e₄,e₅,e₆⟩ := he r hr
    have ep : pressure n a r (Y r) = P r := by
      simp [pressure,Y,F]
      linear_combination -ed/2
    ext i
    unfold rhs
    rw [ep]
    unfold euler at e₁ e₂ e₃ e₄ e₅ e₆
    fin_cases i <;> simp [Y,D,F,e₁,e₂,e₃,e₄,e₅,e₆]
  intro H
  have h1 := congrFun H 0
  have h2 := congrFun H 1
  have h3 := congrFun H 2
  simp at h1 h2 h3
  have hY : Y 1 = 0 := by
    ext i
    fin_cases i <;> simp [Y,F,hx1,hy1,hz1,h1,h2,h3]
  obtain ⟨r,hr,hr'⟩ := hne
  have H' := propagate hD hd eq hY hr
  have ex : x r = 0 := congrFun H' 0
  have ey : y r = 0 := congrFun H' 1
  have ez : z r = 0 := congrFun H' 2
  simp [ex,ey,ez] at hr'

end Pipeflow.EnergyMargin
