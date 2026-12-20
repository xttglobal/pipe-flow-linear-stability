/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinWork
import Pipeflow.ModalExistGreen

/-! # The complex energy identity for forced modes -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal
open scoped ComplexConjugate

variable {R a : ℝ} {n : ℤ} {z : ℂ} {u f : DiscVector}

/-- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Corollary 9.8, with p = 2. -/
lemma green_of_density
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω)) :
    ∀ i v w dv (dw : Fin 2 → DiscScalar), DiscD True i v dv →
      (∀ j, DiscD False j w (dw j)) → inner ℂ v (dw i) = -inner ℂ dv w := by
  intro i v w dv dw hv hw
  have h := green density (hw 0) (hw 1) i hv
  rw [show ![dw 0, dw 1] = dw by funext j; fin_cases j <;> rfl] at h
  rw [← inner_conj_symm v (dw i), ← inner_conj_symm dv w, h, map_neg, neg_neg]

private def grad (a : ℝ) (p : DiscScalar) (dp : Fin 2 → DiscScalar) : DiscVector :=
  ![dp 0, dp 1, (I * a) • p]

private def liftShear (u : DiscVector) (j : Fin 3) : DiscScalar :=
  if j = 2 then (2 : ℂ) • shear (WithLp.toLp 2 u) else 0

private lemma shear_ae' (u : DiscVector) (j : Fin 3) : ∀ᵐ x ∂discMeasure,
    liftShear u j x = (if j = 2 then 2 * ((x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x) else 0) := by
  by_cases h : j = 2
  · rw [liftShear, if_pos h]
    filter_upwards [Lp.coeFn_smul (2 : ℂ) (shear (WithLp.toLp 2 u)),
      shear_ae (WithLp.toLp 2 u)] with x hx hy
    rw [if_pos h, hx, Pi.smul_apply, smul_eq_mul, hy]
  · simp only [liftShear, if_neg h]
    exact Lp.coeFn_zero ℂ 2 discMeasure

private lemma grad_ae (a : ℝ) (p : DiscScalar) (dp : Fin 2 → DiscScalar) (j : Fin 3) :
    ∀ᵐ x ∂discMeasure, grad a p dp j x = ![dp 0 x, dp 1 x, I * a * p x] j := by
  fin_cases j
  · exact Filter.Eventually.of_forall fun _ => rfl
  · exact Filter.Eventually.of_forall fun _ => rfl
  · exact Lp.coeFn_smul (I * a) p

private lemma unpack (h : ForcedMode R a n z u f) :
    ∃ (p : DiscScalar) (d : Fin 2 → DiscVector) (dd : Fin 2 → Fin 2 → DiscVector)
      (dp : Fin 2 → DiscScalar), ModeType n u p ∧
      (∀ i j, DiscD True i (u j) (d i j)) ∧
      (∀ i k j, DiscD False k (d i j) (dd i k j)) ∧
      (∀ i, DiscD False i p (dp i)) ∧ d 0 0 + d 1 1 + (I * a) • u 2 = 0 ∧
      ∀ j, z • u j + (I * a) • base (u j) - liftShear u j + grad a p dp j =
        (R : ℂ)⁻¹ • (dd 0 0 j + dd 1 1 j - (a : ℂ)^2 • u j) + f j := by
  obtain ⟨p,d,dd,dp,ht,hd,hdd,hp,he⟩ := h
  refine ⟨p,d,dd,dp,ht,hd,hdd,hp,?_,?_⟩
  · apply Lp.ext
    filter_upwards [he, Lp.coeFn_add (d 0 0 + d 1 1) ((I * a) • u 2),
      Lp.coeFn_add (d 0 0) (d 1 1), Lp.coeFn_smul (I * a) (u 2), Lp.coeFn_zero ℂ 2 discMeasure]
      with x hx h1 h2 h3 h4
    simpa only [h1, h2, h3, h4, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx.1
  intro j
  apply Lp.ext
  let X := z • u j + (I * a) • base (u j)
  let Y := dd 0 0 j + dd 1 1 j - (a : ℂ)^2 • u j
  filter_upwards [he, Lp.coeFn_add (X - liftShear u j) (grad a p dp j),
    Lp.coeFn_sub X (liftShear u j), Lp.coeFn_add (z • u j) ((I * a) • base (u j)),
    Lp.coeFn_smul z (u j), Lp.coeFn_smul (I * a) (base (u j)), base_ae (u j),
    shear_ae' u j, grad_ae a p dp j, Lp.coeFn_add ((R : ℂ)⁻¹ • Y) (f j),
    Lp.coeFn_smul (R : ℂ)⁻¹ Y, Lp.coeFn_sub (dd 0 0 j + dd 1 1 j) ((a : ℂ)^2 • u j),
    Lp.coeFn_add (dd 0 0 j) (dd 1 1 j), Lp.coeFn_smul ((a : ℂ)^2) (u j)]
      with x hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [h1, h9]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, h10, X, Y, h3, h4,
    h5, h6, h7, h8, h11, h12, h13]
  simpa only [add_mul, mul_assoc, div_eq_inv_mul] using hx.2 j

private lemma pressure_work
    (hGreen : ∀ i v w dv (dw : Fin 2 → DiscScalar), DiscD True i v dv →
      (∀ j, DiscD False j w (dw j)) → inner ℂ v (dw i) = -inner ℂ dv w)
    {p : DiscScalar} {d : Fin 2 → DiscVector} {dp : Fin 2 → DiscScalar}
    (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hp : ∀ i, DiscD False i p (dp i))
    (hdiv : d 0 0 + d 1 1 + (I * a) • u 2 = 0) :
    ∑ j, inner ℂ (u j) (grad a p dp j) = 0 := by
  have h := congrArg (fun g => inner ℂ g p) hdiv
  simp only [inner_add_left, inner_smul_left, map_mul, conj_I, conj_ofReal, inner_zero_left] at h
  rw [Fin.sum_univ_three]
  change inner ℂ (u 0) (dp 0) + inner ℂ (u 1) (dp 1) + inner ℂ (u 2) ((I*a) • p) = 0
  rw [hGreen _ _ _ _ dp (hd 0 0) hp, hGreen _ _ _ _ dp (hd 1 1) hp, inner_smul_right]
  linear_combination -h

/-- Testing each momentum equation against its own velocity eliminates the
pressure exactly. -/
lemma energy
    (hGreen : ∀ i v w dv (dw : Fin 2 → DiscScalar), DiscD True i v dv →
      (∀ j, DiscD False j w (dw j)) → inner ℂ v (dw i) = -inner ℂ dv w)
    (h : ForcedMode R a n z u f) :
    ∃ (p : DiscScalar) (d : Fin 2 → DiscVector), ModeType n u p ∧ (∀ i j, DiscD True i (u j) (d i j)) ∧
      d 0 0 + d 1 1 + (I * a) • u 2 = 0 ∧
      z * ↑(discSize u ^ 2) + I * a * speed u - work u =
      -↑((discSize (d 0) ^ 2 + discSize (d 1) ^ 2 + a^2 * discSize u ^ 2) / R) + load u f := by
  obtain ⟨p,d,dd,dp,ht,hd,hdd,hp,hdiv,he⟩ := unpack h
  refine ⟨p,d,ht,hd,hdiv,?_⟩
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
    congrArg (fun v => inner ℂ (u j) v) (he j)
  have hs : ∑ j, inner ℂ (u j) (liftShear u j) = work u := by
    simp [liftShear, work, Fin.sum_univ_three, inner_smul_right]
  have hi (i j) := hGreen _ _ _ _ (fun k => dd i k j) (hd i j) (fun k => hdd i k j)
  have hu (v : DiscVector) : ∑ j, inner ℂ (v j) (v j) = ↑(discSize v ^ 2) := by
    simp [size_sq, Fin.sum_univ_three, inner_self_eq_norm_sq_to_K]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hi, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hs, pressure_work hGreen hd hp hdiv,
    hu, base_inner, ← ofReal_sum, add_zero] at hsum
  simp only [speed, load, ofReal_div, ofReal_add, ofReal_mul, ofReal_pow a, Finset.sum_sub_distrib]
  linear_combination hsum

end Pipeflow.DecayWork
