/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesRange

/-! # Recovering the velocity and its derivatives as bounded operators -/

noncomputable section
namespace Pipeflow.Stokes
open scoped InnerProductSpace ComplexConjugate

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma bounds {R τ x y z : ℝ} (hr : 0 < R) (ht : 16*(R+1) ≤ τ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : τ*x^2 + y^2/R ≤ x*z) : x ≤ z ∧ y ≤ z := by
  have hk : τ*x ≤ z := by
    rcases hx.eq_or_lt with h0|h0
    · rw [← h0, mul_zero]; exact hz
    apply le_of_mul_le_mul_left _ h0
    linarith only [h, div_nonneg (sq_nonneg y) hr.le]
  have hu := (mul_le_mul_of_nonneg_right ht hx).trans hk
  refine ⟨by linarith only [hu,hx,mul_nonneg hr.le hx], (sq_le_sq₀ hy hz).mp ?_⟩
  have h' : y^2 ≤ x*z*R := (div_le_iff₀ hr).mp (by
    linarith only [h,mul_nonneg (show 0 ≤ τ by linarith only [ht,hr]) (sq_nonneg x)])
  have hx' : x*R ≤ z := by linarith only [hu,hx,mul_nonneg hr.le hx]
  linarith only [h',mul_le_mul_of_nonneg_right hx' hz]

/-- The energy pairing determines both entries of a solution. In particular
no continuity of the choice of weak derivatives needs to be assumed. -/
theorem operators {R τ : ℝ} (hr : 0 < R) (ht : 16*(R+1) ≤ τ)
    (S : H → E → H → Prop)
    (hex : ∀ f, ∃ u d, S u d f ∧ (u = 0 → f = 0))
    (hpair : ∀ u a f v b g, S u a f → S v b g →
      ⟪a,b⟫_ℂ = (R:ℂ) * (⟪u,g⟫_ℂ - (τ:ℂ) * ⟪u,v⟫_ℂ)) :
    ∃ (K : H →L[ℂ] H) (D : H →L[ℂ] E), Function.Injective K ∧
      (∀ f, τ*‖K f‖^2 + ‖D f‖^2/R = (⟪K f,f⟫_ℂ).re) ∧
      ∀ u d f, S u d f ↔ K f = u ∧ D f = d := by
  choose k d hk hi using hex
  have hs (u a f) (hu : S u a f) (g : H) : ⟪u,g⟫_ℂ = ⟪f,k g⟫_ℂ := by
    have h := congrArg (conj : ℂ → ℂ) (hpair _ _ _ _ _ _ (hk g) hu)
    rw [inner_conj_symm, hpair _ _ _ _ _ _ hu (hk g), map_mul, map_sub, map_mul,
      inner_conj_symm, inner_conj_symm, Complex.conj_ofReal, Complex.conj_ofReal] at h
    exact sub_left_inj.mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h)
  have hsym (f g) := hs _ _ _ (hk f) g
  let L : H →ₗ[ℂ] H := {
    toFun := k
    map_add' := fun f g => ext_inner_right ℂ fun w => by
      rw [hsym, inner_add_left, inner_add_left, hsym, hsym]
    map_smul' := fun c f => ext_inner_right ℂ fun w => by
      simp only [RingHom.id_apply, hsym, inner_smul_left] }
  have hp (x y) : ⟪d x,d y⟫_ℂ = (R:ℂ) * (⟪L x,y⟫_ℂ - (τ:ℂ) * ⟪L x,L y⟫_ℂ) :=
    hpair _ _ _ _ _ _ (hk x) (hk y)
  let J : H →ₗ[ℂ] E := {
    toFun := d
    map_add' := by
      intro f g
      have ho (x) : ⟪d x,d (f+g) - (d f+d g)⟫_ℂ = 0 := by
        simp only [inner_sub_right, inner_add_right, hp, map_add]
        ring
      rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_add_left,
        ho, ho, ho, add_zero, sub_zero]
    map_smul' := by
      intro c f
      have ho (x) : ⟪d x,d (c • f) - c • d f⟫_ℂ = 0 := by
        simp only [inner_sub_right, inner_smul_right, hp, map_smul]
        ring
      rw [RingHom.id_apply, ← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left,
        inner_smul_left, ho, ho, mul_zero, sub_zero] }
  have he (f) : τ*‖L f‖^2 + ‖J f‖^2/R = (⟪L f,f⟫_ℂ).re := by
    have h : ⟪J f,J f⟫_ℂ = (R:ℂ) * (⟪L f,f⟫_ℂ - (τ:ℂ) * ⟪L f,L f⟫_ℂ) := hp f f
    have e (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    have e' (v : E) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    replace h := congrArg Complex.re h
    simp only [e, e', Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
    rw [h, mul_div_cancel_left₀ _ hr.ne', add_sub_cancel]
  have hb (f) := bounds hr ht (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ((he f).le.trans (re_inner_le_norm (𝕜 := ℂ) (L f) f))
  let K := L.mkContinuous 1 fun f => by rw [one_mul]; exact (hb f).1
  let D := J.mkContinuous 1 fun f => by rw [one_mul]; exact (hb f).2
  refine ⟨K,D,?_,he,?_⟩
  · intro f g h
    exact sub_eq_zero.mp (hi (f-g) (show K (f-g) = 0 by rw [map_sub, h, sub_self]))
  · intro u a f
    constructor
    · intro hu
      have hv : k f = u := ext_inner_right ℂ fun x => (hsym f x).trans (hs _ _ _ hu x).symm
      refine ⟨hv,?_⟩
      change d f = a
      rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_sub_right,
        inner_sub_right, hpair _ _ _ _ _ _ (hk f) (hk f), hpair _ _ _ _ _ _ (hk f) hu,
        hpair _ _ _ _ _ _ hu (hk f), hpair _ _ _ _ _ _ hu hu, hv, sub_self]
    · rintro ⟨rfl,rfl⟩
      exact hk f

end Pipeflow.Stokes
