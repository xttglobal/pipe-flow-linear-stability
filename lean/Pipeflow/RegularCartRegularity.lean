/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.RegularCartVariational

/-! Instantiation of the scalar and Stokes boundary regularity theorems.
The weak identities use complex test functions, equivalently real and
imaginary parts. Boundary data are specified by a Sobolev lifting. -/

noncomputable section
namespace Pipeflow.RegularCart

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- L. C. Evans, *Partial Differential Equations*, second edition, §6.3.2,
Theorem 5, conclusion (76). Apply it with identity principal matrix and
zero lower-order coefficients. -/
theorem poisson_gain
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
    {m : ℕ} {v : DiscScalar} {dv dd : Fin 2 → DiscScalar} {F : Scalar 2}
    (hd : ∀ i, DiscD True i v (dv i)) (hdd : ∀ i, DiscD False i (dv i) (dd i))
    (hF : F ∈ H m) (he : ∀ᵐ x ∂discMeasure, F x = -(dd 0 x + dd 1 x)) :
    ⇑v ∈ H (m+2) := by
  refine evans 2 (by decide) m unitDisc disc_open disc_connected disc_bounded
    defining disc_smooth disc_sublevel disc_regular
    (fun i j _ => if i = j then 1 else 0) (fun _ _ => 0) (fun _ => 0)
    (fun _ _ => contDiffOn_const) (fun _ => contDiffOn_const) contDiffOn_const ?_
    v F (fun i => dv i) (Lp.memLp v) (fun i => Lp.memLp (dv i)) hd hF ?_
  · exact ⟨1, zero_lt_one, fun x hx ξ => by simp [Fin.sum_univ_two, sq]⟩
  intro φ hφ kφ hs
  simpa [Fin.sum_univ_two, D, discMeasure] using tested_poisson hdd he hφ kφ hs

/-- R. Temam, *Navier-Stokes Equations. Theory and Numerical Analysis*,
1977, Chapter I, §2.5, Proposition 2.2, conclusion (2.45) for the generalized
Stokes equations (2.40)–(2.42). The divergence datum need not vanish. -/
theorem stokes_gain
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
    {m : ℕ} {ν : ℝ} {v : Fin 2 → DiscScalar} {dv dd : Fin 2 → Fin 2 → DiscScalar}
    {p : DiscScalar} {dp : Fin 2 → DiscScalar} {F : Fin 2 → Scalar 2} {G : Scalar 2}
    (hm : 0 < m) (hν : 0 < ν)
    (hd : ∀ i j, DiscD True i (v j) (dv i j)) (hdd : ∀ i j, DiscD False i (dv i j) (dd i j))
    (hdp : ∀ i, DiscD False i p (dp i))
    (hF : ∀ j, F j ∈ H m) (hG : G ∈ H (m+1))
    (hdiv : ∀ᵐ x ∂discMeasure, dv 0 0 x + dv 1 1 x = G x)
    (he : ∀ j, ∀ᵐ x ∂discMeasure, F j x = -(ν : ℂ) * (dd 0 j x + dd 1 j x) + dp j x) :
    (∀ j, ⇑(v j) ∈ H (m+2)) ∧ ⇑p ∈ H (m+1) := by
  refine temam 2 le_rfl m hm 2 (by norm_num) (by norm_num) unitDisc disc_open disc_bounded
    defining disc_smooth disc_sublevel disc_regular ν hν
    (fun j => v j) F (fun _ => 0) (fun i j => dv i j) p G
    (fun j => Lp.memLp (v j)) (fun i j => Lp.memLp (dv i j)) (Lp.memLp p)
    (fun i j => interior (hd i j)) (fun j => zero_mem_W _) ?_ hF hG ?_ ?_
  · intro i j
    refine ⟨0, zero_mem_W _, zero_partial, ?_⟩
    rw [sub_zero, sub_zero]
    exact hd i j
  · simpa only [Fin.sum_univ_two, discMeasure] using hdiv
  · intro j φ hφ kφ hs
    exact tested_stokes (v := fun i => dv i j) (dd := fun i => dd i j)
      (fun i => hdd i j) (hdp j) (he j) hφ kφ hs

end Pipeflow.RegularCart
