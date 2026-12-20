/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartRepresentatives
import Pipeflow.RegularCartRegularity

/-! # Cartesian regularity and the angular reduction -/

noncomputable section
namespace Pipeflow

open MeasureTheory Set Complex RegularCart
open scoped ContDiff ENNReal

/-- A Cartesian eigenpair has a nonzero regular cylindrical representative.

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
theorem regularCartesian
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
    {R a : ℝ} {n : ℤ} {s : ℂ} (hR : 0 < R) (hs : Eigen R a n s) :
    RadialEigen R a n s := by
  obtain ⟨u, p, d, dd, dp, hu, hm, hd, hdd, hdp, he⟩ := hs
  let Z := fun x : DiscPoint => s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
  let B := fun x => -Z x - (a : ℂ)^2 / R
  let C := fun x => -(R : ℂ) * Z x - (a : ℂ)^2
  let L := fun (i : Fin 2) (x : DiscPoint) => 2 * (R : ℂ) * x i
  let A := fun x => C x * u 2 x + L 0 x * u 0 x + L 1 x * u 1 x +
    (-(R : ℂ) * I * a) * p x
  let F := fun (j : Fin 2) x => B x * u j.castSucc x
  let G := fun x => (-I * a) * u 2 x
  have hX (i : Fin 2) : ContDiff ℝ ∞ (fun x : DiscPoint => (x i : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  have hZ : ContDiff ℝ ∞ Z := contDiff_const.add (contDiff_const.mul
    ((contDiff_const.sub ((hX 0).pow 2)).sub ((hX 1).pow 2)))
  have hB : ContDiff ℝ ∞ B := hZ.neg.sub contDiff_const
  have hC : ContDiff ℝ ∞ C := (contDiff_const.mul hZ).sub contDiff_const
  have hL (i) : ContDiff ℝ ∞ (L i) := contDiff_const.mul (hX i)
  have hAeq : ∀ᵐ x ∂discMeasure, A x = -(dd 0 0 2 x + dd 1 1 2 x) := by
    filter_upwards [he] with x hx
    have hz := hx.2 2
    simp at hz
    rw [eq_div_iff (ofReal_ne_zero.mpr hR.ne')] at hz
    unfold A L C Z
    linear_combination -hz
  have hFeq (j : Fin 2) : ∀ᵐ x ∂discMeasure,
      F j x = -(↑(R⁻¹) : ℂ) * (dd 0 0 j.castSucc x + dd 1 1 j.castSucc x) + dp j x := by
    filter_upwards [he] with x hx
    have hv := hx.2 j.castSucc
    have hne : j.castSucc ≠ 2 := by fin_cases j <;> decide
    have hG : (![dp 0 x, dp 1 x, I * a * p x] : Fin 3 → ℂ) j.castSucc = dp j x := by
      fin_cases j <;> rfl
    rw [if_neg hne, hG] at hv
    unfold F B Z
    simp only [div_eq_mul_inv, ofReal_inv] at hv ⊢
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
        H_add (H_add (H_add (H_mul hC (ih.1 2)) (H_mul (hL 0) (ih.1 0)))
          (H_mul (hL 1) (ih.1 1))) (H_mul contDiff_const ih.2)
      have hw := (mem_H_succ.mp (poisson_gain evans (dv := fun i => d i 2)
        (dd := fun i => dd i i 2) (fun i => hd i 2) (fun i => hdd i i 2) hA hAeq)).1
      have hF (j : Fin 2) : F j ∈ H (k+1) := H_mul hB (ih.1 _)
      have hG : G ∈ H (k+2) := H_mul contDiff_const hw
      have ht := stokes_gain temam (v := fun j => u j.castSucc)
        (dv := fun i j => d i j.castSucc) (dd := fun i j => dd i i j.castSucc)
        (Nat.succ_pos k) (inv_pos.mpr hR) (fun i j => hd i _) (fun i j => hdd i i _)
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
  exact radial_of_smooth whitney hu hm hd hdd hdp he hU hP eU eP

end Pipeflow
