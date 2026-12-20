/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartesian
import Pipeflow.EnergyMarginForm
import Pipeflow.ModalGraphDomain
import Pipeflow.EnergyCartModes

/-! # Cartesian regularity for the energy eigenproblem at R = 81 -/

noncomputable section
namespace Pipeflow

open MeasureTheory Set Complex RegularCart
open scoped ContDiff ENNReal

namespace EnergyCart

variable {a t : ℝ} {n : ℤ}
  {u : DiscVector} {p : DiscScalar} {d : Fin 2 → DiscVector}
  {dd : Fin 2 → Fin 2 → DiscVector} {dp : Fin 2 → DiscScalar}
  {F : Fin 3 → DiscPoint → ℂ} {P : DiscPoint → ℂ}

private theorem on_disc {f g : DiscPoint → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[discMeasure] g) : EqOn f g unitDisc :=
  Measure.eqOn_open_of_ae_eq (μ := volume) h disc_open hf.continuousOn hg.continuousOn

/-- The smooth Cartesian representatives restrict to a no-slip energy eigenfield.
The even factorization is Whitney's theorem as stated in Golubitsky and Guillemin,
*Stable Mappings and Their Singularities*, Chapter IV, §3, Example (A), p. 108. -/
private theorem of_smooth
    (whitney : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Even f →
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2))
    (hu : u ≠ 0) (hm : ModeType n u p)
    (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hdd : ∀ i k j, DiscD False k (d i j) (dd i k j))
    (hdp : ∀ i, DiscD False i p (dp i))
    (he : ∀ᵐ x ∂discMeasure,
      let W := (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x
      let T : Fin 3 → ℂ := ![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x, W]
      let G : Fin 3 → ℂ := ![dp 0 x, dp 1 x, I * a * p x]
      d 0 0 x + d 1 1 x + I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, (t : ℂ) * u j x - T j + G j =
        (dd 0 0 j x + dd 1 1 j x - (a : ℂ)^2 * u j x) / 81)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hP : ContDiff ℝ ∞ P)
    (eF : ∀ j, F j =ᵐ[discMeasure] u j) (eP : P =ᵐ[discMeasure] p) :
    EnergyEigen a n t := by
  have hi : ContDiff ℝ ∞ (fun x => I * F 1 x) := contDiff_const.mul (hF 1)
  have hpos := angular_pointwise hm.1 ((hF 0).add hi).continuous (by
    filter_upwards [eF 0, eF 1] with x h₀ h₁
    simp only [h₀, h₁])
  have hneg := angular_pointwise hm.2.1 ((hF 0).sub hi).continuous (by
    filter_upwards [eF 0, eF 1] with x h₀ h₁
    simp only [h₀, h₁])
  have hw := angular_pointwise hm.2.2.1 (hF 2).continuous (eF 2)
  have hp := angular_pointwise hm.2.2.2 hP.continuous eP
  have wall (j : Fin 3) := at_wall (hd 0 j) (hF j) (eF j)
  have eD (i j) := identify_D (hd i j) (hF j) (eF j)
  have eDD (i j) := identify_D (hdd i i j) (smooth_D (hF j) i) (eD i j)
  have eDP (i) := identify_D (hdp i) hP eP
  have cF (j) := (hF j).continuous
  have cP := hP.continuous
  have cD (i j) := (smooth_D (hF j) i).continuous
  have cDD (i j) := (smooth_D (smooth_D (hF j) i) i).continuous
  have cDP (i) := (smooth_D hP i).continuous
  let B := fun j x => (D 0 (D 0 (F j)) x + D 1 (D 1 (F j)) x - (a : ℂ)^2 * F j x) / 81
  have cB (j) : Continuous (B j) :=
    (((cDD 0 j).add (cDD 1 j)).sub (continuous_const.mul (cF j))).div_const _
  have ediv : EqOn (fun x => D 0 (F 0) x + D 1 (F 1) x + I * a * F 2 x)
      (fun _ => 0) unitDisc := by
    apply on_disc (((cD 0 0).add (cD 1 1)).add (continuous_const.mul (cF 2))) continuous_const
    filter_upwards [he, eD 0 0, eD 1 1, eF 2] with x hx h₀ h₁ h₂
    simpa only [Pi.add_apply, Pi.mul_apply, h₀, h₁, h₂] using hx.1
  have eq₀ : EqOn (fun x => t * F 0 x - (x 0 : ℂ) * F 2 x + D 0 P x) (B 0) unitDisc := by
    refine on_disc ?_ (cB 0) ?_
    · fun_prop
    filter_upwards [he, eF 0, eF 2, eDD 0 0, eDD 1 0, eDP 0] with x hx h₀ h₁ h₂ h₃ h₄
    simpa [B, h₀, h₁, h₂, h₃, h₄] using hx.2 0
  have eq₁ : EqOn (fun x => t * F 1 x - (x 1 : ℂ) * F 2 x + D 1 P x) (B 1) unitDisc := by
    refine on_disc ?_ (cB 1) ?_
    · fun_prop
    filter_upwards [he, eF 1, eF 2, eDD 0 1, eDD 1 1, eDP 1] with x hx h₀ h₁ h₂ h₃ h₄
    simpa [B, h₀, h₁, h₂, h₃, h₄] using hx.2 1
  have eq₂ : EqOn (fun x => t * F 2 x - ((x 0 : ℂ) * F 0 x + (x 1 : ℂ) * F 1 x) +
      I * a * P x) (B 2) unitDisc := by
    refine on_disc ?_ (cB 2) ?_
    · fun_prop
    filter_upwards [he, eF 0, eF 1, eF 2, eDD 0 2, eDD 1 2, eP]
      with x hx h₀ h₁ h₂ h₃ h₄ h₅
    simpa [B, h₀, h₁, h₂, h₃, h₄, h₅] using hx.2 2
  obtain ⟨h₀, h₁⟩ := vector_spin (hF 0) (hF 1) hpos hneg
  have hx (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :=
    ray_mem (show r ∈ Ioo (-1 : ℝ) 1 from ⟨lt_trans (by norm_num) hr.1, hr.2⟩)
  have eqs (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :=
    on_ray (a := a) (t := t) (hF 0) (hF 1) (hF 2) hP h₀ h₁
      (fun _ => spin_eigen (hF 2) hw) (fun _ => spin_eigen hP hp) hr
      ⟨ediv (hx r hr), eq₀ (hx r hr), eq₁ (hx r hr), eq₂ (hx r hr)⟩
  exact ⟨tr (F 0), tr (F 1), tr (F 2), tr P,
    ⟨smooth_tr (hF 0), smooth_tr (hF 1), smooth_tr (hF 2), wall 0, wall 1, wall 2,
      fun r hr => (eqs r hr).1⟩, smooth_tr hP,
    axis_regular whitney ((hF 0).add hi) hpos, axis_regular whitney ((hF 0).sub hi) hneg,
    axis_regular whitney (hF 2) hw, axis_regular whitney hP hp,
    nonzero_on_ray hu eF hpos hneg hw, fun r hr => (eqs r hr).2⟩

end EnergyCart

/-- A Cartesian energy eigenpair has a nonzero regular cylindrical representative.

The general analytic inputs are stated explicitly. Their uses are the
regularity conclusions, without the accompanying norm estimates.

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5 (76).
* R. Temam, *Navier-Stokes Equations. Theory and Numerical Analysis*, 1977,
  Ch. I, §2.5, Proposition 2.2 (2.45).
* E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions*, Ch. VI, §3, Theorem 5, simultaneous Sobolev extension.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12,
  Part I, Case A, Sobolev embedding on the whole space.
* M. Golubitsky and V. Guillemin, *Stable Mappings and Their Singularities*,
  Chapter IV, §3, Example (A), p. 108 (Whitney’s theorem).

We use regular defining functions for bounded smooth domains. The trace
condition is given by testing zero extensions after subtracting the boundary
lifting. Real-coefficient equations are taken componentwise over ℂ. -/
theorem energyCartesian
    (evans : ∀ (d : ℕ), 0 < d → ∀ (m : ℕ) (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → ∀ ρ : Space d → ℝ, ContDiff ℝ (m+2 : ℕ) ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∀ (A : Fin d → Fin d → Space d → ℝ) (b : Fin d → Space d → ℝ) (c : Space d → ℝ),
      (∀ i j, ContDiffOn ℝ (m+1 : ℕ) (A i j) (closure Ω)) →
      (∀ i, ContDiffOn ℝ (m+1 : ℕ) (b i) (closure Ω)) → ContDiffOn ℝ (m+1 : ℕ) c (closure Ω) →
      (∃ ell : ℝ, 0 < ell ∧ ∀ x ∈ Ω, ∀ ξ : Space d,
        ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j) →
      ∀ (v f : Scalar d) (dv : Fin d → Scalar d),
      v ∈ W Ω 2 0 → (∀ i, dv i ∈ W Ω 2 0) → (∀ i, dv i ∈ partials Ω True i v) →
      f ∈ W Ω 2 m →
      (∀ φ : Scalar d, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, φ x * f x ∂volume.restrict Ω) =
          (∑ i, ∑ j, ∫ x, (A i j x : ℂ) * fderiv ℝ φ x (Pi.single i 1) * dv j x
            ∂volume.restrict Ω) +
          (∑ i, ∫ x, (b i x : ℂ) * φ x * dv i x ∂volume.restrict Ω) +
          ∫ x, (c x : ℂ) * φ x * v x ∂volume.restrict Ω) →
      v ∈ W Ω 2 (m+2))
    (temam : ∀ (d : ℕ), 2 ≤ d → ∀ (m : ℕ), 0 < m → ∀ (q : ℝ≥0∞), 1 < q → q < ⊤ →
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ ρ : Space d → ℝ, ContDiff ℝ (m+2 : ℕ) ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∀ (ν : ℝ), 0 < ν → ∀ (v f w : Fin d → Scalar d) (dv : Fin d → Fin d → Scalar d)
        (p g : Scalar d),
      (∀ j, v j ∈ W Ω q 0) → (∀ i j, dv i j ∈ W Ω q 0) → p ∈ W Ω q 0 →
      (∀ i j, dv i j ∈ partials Ω False i (v j)) →
      (∀ j, w j ∈ W Ω q (m+2)) →
      (∀ i j, ∃ dw ∈ W Ω q (m+1), dw ∈ partials Ω False i (w j) ∧
        dv i j - dw ∈ partials Ω True i (v j - w j)) →
      (∀ j, f j ∈ W Ω q m) → g ∈ W Ω q (m+1) →
      (∀ᵐ x ∂volume.restrict Ω, ∑ i, dv i i x = g x) →
      (∀ j (φ : Scalar d), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, φ x * f j x ∂volume.restrict Ω) =
          ν * (∑ i, ∫ x, fderiv ℝ φ x (Pi.single i 1) * dv i j x ∂volume.restrict Ω) -
            ∫ x, fderiv ℝ φ x (Pi.single j 1) * p x ∂volume.restrict Ω) →
      (∀ j, v j ∈ W Ω q (m+2)) ∧ p ∈ W Ω q (m+1))
    (stein : ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → ∀ ρ : Space d → ℝ, ContDiff ℝ 1 ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∃ E : Scalar d → Scalar d, ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (k : ℕ) (f : Scalar d),
        f ∈ W Ω q k → E f ∈ W univ q k ∧ E f =ᵐ[volume.restrict Ω] f)
    (sobolev : ∀ (d : ℕ), 0 < d → ∀ (q : ℝ≥0∞), 1 ≤ q → q < ⊤ →
      ∀ (m j : ℕ), (d : ℝ≥0∞) < m * q → ∀ f ∈ W (univ : Set (Space d)) q (m+j),
        ∃ g, ContDiff ℝ j g ∧ g =ᵐ[volume] f)
    (whitney : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Even f →
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2))
    (a t : ℝ) (n : ℤ) (y : Graph.domain n) (hu : Graph.vel y ≠ 0)
    (he : ∀ᵐ x ∂discMeasure,
      let u := Graph.vel y
      let W := (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x
      let F : Fin 3 → ℂ := ![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x, W]
      let G : Fin 3 → ℂ := ![Graph.dp y 0 x, Graph.dp y 1 x, I * a * Graph.prs y x]
      Graph.du y 0 0 x + Graph.du y 1 1 x + I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, (t : ℂ) * u j x - F j + G j =
        (Graph.ddu y 0 0 j x + Graph.ddu y 1 1 j x - (a : ℂ)^2 * u j x) / 81) :
    EnergyEigen a n t := by
  rcases y with ⟨⟨u, p, d, dd, dp⟩, hy⟩
  change ModeType n u p ∧ (∀ i j, DiscD True i (u j) (d i j)) ∧
    (∀ i k j, DiscD False k (d i j) (dd i k j)) ∧ (∀ i, DiscD False i p (dp i)) at hy
  obtain ⟨hm, hd, hdd, hdp⟩ := hy
  change u ≠ 0 at hu
  dsimp only [Graph.vel, Graph.du, Graph.ddu, Graph.dp, Graph.prs] at he
  let B := -(t : ℂ) - (a : ℂ)^2 / 81
  let C := -81 * (t : ℂ) - (a : ℂ)^2
  let L := fun (i : Fin 2) (x : DiscPoint) => 81 * (x i : ℂ)
  let A := fun x => C * u 2 x + L 0 x * u 0 x + L 1 x * u 1 x + (-81 * I * a) * p x
  let F := fun (j : Fin 2) x => B * u j.castSucc x + (x j : ℂ) * u 2 x
  let G := fun x => (-I * a) * u 2 x
  have hX (i : Fin 2) : ContDiff ℝ ∞ (fun x : DiscPoint => (x i : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  have hL (i) : ContDiff ℝ ∞ (L i) := contDiff_const.mul (hX i)
  have hAeq : ∀ᵐ x ∂discMeasure, A x = -(dd 0 0 2 x + dd 1 1 2 x) := by
    filter_upwards [he] with x hx
    have hz := hx.2 2
    simp at hz
    unfold A L C
    linear_combination -81 * hz
  have hFeq (j : Fin 2) : ∀ᵐ x ∂discMeasure,
      F j x = -(↑((81 : ℝ)⁻¹) : ℂ) * (dd 0 0 j.castSucc x + dd 1 1 j.castSucc x) + dp j x := by
    filter_upwards [he] with x hx
    have hv := hx.2 j.castSucc
    have hT : (![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x,
        (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x] : Fin 3 → ℂ) j.castSucc =
        (x j : ℂ) * u 2 x := by fin_cases j <;> rfl
    have hG : (![dp 0 x, dp 1 x, I * a * p x] : Fin 3 → ℂ) j.castSucc = dp j x := by
      fin_cases j <;> rfl
    rw [hT, hG] at hv
    unfold F B
    rw [ofReal_inv, ofReal_ofNat]
    linear_combination -hv
  have hGeq : ∀ᵐ x ∂discMeasure, d 0 0 x + d 1 1 x = G x := by
    filter_upwards [he] with x hx
    unfold G
    linear_combination hx.1
  have hall (k : ℕ) : (∀ j, ⇑(u j) ∈ H (k+1)) ∧ ⇑p ∈ H (k+1) := by
    induction k with
    | zero =>
      exact ⟨fun j => H_one (dv := fun i => d i j) (fun i => hd i j),
        mem_H_succ.mpr ⟨Lp.memLp p, fun i => ⟨_, Lp.memLp (dp i), hdp i⟩⟩⟩
    | succ k ih =>
      have hA : A ∈ H (k+1) :=
        H_add (H_add (H_add (H_mul contDiff_const (ih.1 2)) (H_mul (hL 0) (ih.1 0)))
          (H_mul (hL 1) (ih.1 1))) (H_mul contDiff_const ih.2)
      have hw := (mem_H_succ.mp (poisson_gain evans (dv := fun i => d i 2)
        (dd := fun i => dd i i 2) (fun i => hd i 2) (fun i => hdd i i 2) hA hAeq)).1
      have hF (j : Fin 2) : F j ∈ H (k+1) :=
        H_add (H_mul contDiff_const (ih.1 _)) (H_mul (hX j) (ih.1 2))
      have hG : G ∈ H (k+2) := H_mul contDiff_const hw
      have ht := stokes_gain temam (v := fun j => u j.castSucc)
        (dv := fun i j => d i j.castSucc) (dd := fun i j => dd i i j.castSucc)
        (Nat.succ_pos k) (by norm_num : 0 < (81 : ℝ)⁻¹) (fun i j => hd i _) (fun i j => hdd i i _)
        hdp hF hG hGeq hFeq
      have hxy (j : Fin 2) := (mem_H_succ.mp (ht.1 j)).1
      refine ⟨?_, ht.2⟩
      intro j
      fin_cases j
      · exact hxy 0
      · exact hxy 1
      · exact hw
  have smoothU (j) : ∃ f, ContDiff ℝ ∞ f ∧ f =ᵐ[discMeasure] u j :=
    smooth_of_all_orders stein sobolev fun k => (mem_H_succ.mp ((hall k).1 j)).1
  choose U hU eU using smoothU
  obtain ⟨P, hP, eP⟩ := smooth_of_all_orders stein sobolev
    (f := p) (fun k => (mem_H_succ.mp (hall k).2).1)
  exact EnergyCart.of_smooth whitney hu hm hd hdd hdp he hU hP eU eP

end Pipeflow
