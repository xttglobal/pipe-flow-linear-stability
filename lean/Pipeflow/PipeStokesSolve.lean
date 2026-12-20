/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesOperators

/-! # The shifted stationary problem with the prescribed weak tests -/

noncomputable section
namespace Pipeflow.Stokes
open scoped InnerProductSpace

private lemma projected {P : Pipe} {R : ℝ} (hr : 0 < R) (τ : ℝ)
    (u f : solenoidalSpace P) (w : Velocity P) :
    (τ:ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • w) ↔
      ∀ v : solenoidalSpace P, -⟪v.val,w⟫_ℂ =
        (R:ℂ) * (⟪v,f⟫_ℂ - (τ:ℂ) * ⟪v,u⟫_ℂ) := by
  letI := solenoidalComplete P
  rw [ext_iff_inner_left ℂ]
  refine forall_congr' fun v => ?_
  erw [inner_sub_right, inner_smul_right (𝕜 := ℂ) v u (τ:ℂ), helmholtz,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← Complex.coe_smul,
    inner_smul_right, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [← neg_inj, ← mul_neg, neg_sub, eq_comm]

/-- A positive self-adjoint realization with strong solutions, together
with integration by parts for the prescribed tests, suffices. Only the
forward regularity inclusion for the domain is needed. -/
theorem solve (P : Pipe) (A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P))
    (ha : ∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ)
    (h0 : ∀ g, (0,g) ∈ A → g = 0)
    (hp : ∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re)
    (hreg : ∀ u g, (u,g) ∈ A → ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
      (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
      ∀ v : solenoidalSpace P, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ)
    (hgreen : ∀ (u v : solenoidalSpace P) (a b : Fin 3 → Velocity P)
      (da db : Fin 3 → Fin 3 → Velocity P), (∀ i, WeakD True i u.val (a i)) →
      (∀ i j, WeakD False j (a i) (da i j)) → (∀ i, WeakD True i v.val (b i)) →
      (∀ i j, WeakD False j (b i) (db i j)) →
      (∑ i, ⟪a i,b i⟫_ℂ) = -⟪u.val,∑ i, db i i⟫_ℂ)
    {R : ℝ} (hr : 0 < R) :
    ∃ τ : ℝ, 16*(R+1) ≤ τ ∧
      ∃ (K : solenoidalSpace P →L[ℂ] solenoidalSpace P)
        (D : solenoidalSpace P →L[ℂ] Velocity P), Function.Injective K ∧
        (∀ f, τ * ‖K f‖^2 + ‖D f‖^2/R ≤ (inner ℂ (K f) f).re) ∧
        ∀ (u : solenoidalSpace P) (v : Velocity P) (f : solenoidalSpace P),
        (∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
          (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
          d 2 = v ∧ (τ : ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)) ↔
            K f = u ∧ D f = v := by
  letI := solenoidalComplete P
  let τ := 16*(R+1) + R⁻¹
  have ht : 16*(R+1) ≤ τ := le_add_of_nonneg_right (inv_nonneg.mpr hr.le)
  have hc : 1 ≤ R*τ := by
    unfold τ
    rw [mul_add, mul_inv_cancel₀ hr.ne']
    exact le_add_of_nonneg_left (by positivity)
  let S (u : solenoidalSpace P) (a : PiLp 2 (fun _ : Fin 3 => Velocity P))
      (f : solenoidalSpace P) := ∃ dd : Fin 3 → Fin 3 → Velocity P,
    (∀ i, WeakD True i u.val (a i)) ∧ (∀ i j, WeakD False j (a i) (dd i j)) ∧
    (τ : ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)
  have hex (f) : ∃ u d, S u d f ∧ (u = 0 → f = 0) := by
    obtain ⟨u,hu⟩ := range A ha hp hc ((R:ℂ) • f)
    obtain ⟨d,dd,hd,he,hf⟩ := hreg _ _ hu
    refine ⟨u, WithLp.toLp 2 d, ⟨dd,hd,he,(projected hr _ _ _ _).mpr ?_⟩, ?_⟩
    · intro v
      erw [← hf, inner_sub_right, inner_smul_right (𝕜 := ℂ) v f (R:ℂ), inner_smul_right, Complex.ofReal_mul]
      ring
    · rintro rfl
      have hh := h0 _ hu
      rw [smul_zero, sub_zero] at hh
      exact (smul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  have hpair : ∀ u a f v b g, S u a f → S v b g →
      ⟪a,b⟫_ℂ = (R:ℂ) * (⟪u,g⟫_ℂ - (τ:ℂ) * ⟪u,v⟫_ℂ) := by
    rintro u a f v b g ⟨da,ha',hda,_⟩ ⟨db,hb,hdb,hg⟩
    rw [PiLp.inner_apply, hgreen u v a.ofLp b.ofLp da db ha' hda hb hdb]
    exact (projected hr _ _ _ _).mp hg u
  obtain ⟨K,J,hi,he,hs⟩ := operators hr ht S hex hpair
  let D : solenoidalSpace P →L[ℂ] Velocity P := (PiLp.proj 2 _ (2 : Fin 3)).comp J
  refine ⟨τ,ht,K,D,hi,fun f => ?_,fun u v f => ?_⟩
  · rw [← he]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (J f) 2) 2) hr.le)
  · constructor
    · rintro ⟨d,dd,hd,hdd,rfl,hf⟩
      obtain ⟨hu,hv⟩ := (hs u (WithLp.toLp 2 d) f).mp ⟨dd,hd,hdd,hf⟩
      exact ⟨hu,congrArg (fun a : PiLp 2 (fun _ : Fin 3 => Velocity P) => a 2) hv⟩
    · rintro ⟨rfl,rfl⟩
      obtain ⟨dd,hd,hdd,hf⟩ := (hs _ _ f).mpr ⟨rfl,rfl⟩
      exact ⟨(J f).ofLp,dd,hd,hdd,rfl,hf⟩

end Pipeflow.Stokes
