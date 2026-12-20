/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeVector
import Pipeflow.ModalExistForce

/-! Transport the axial speed and the shear through a scalar partial transform. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex

variable {P : Pipe}

lemma in_pipe (P : Pipe) : ∀ᵐ x ∂P.μ, x ∈ pipe := by
  have hp : IsOpen pipe :=
    isOpen_lt (by fun_prop : Continuous fun x : Point => x 0 ^ 2 + x 1 ^ 2) continuous_const
  have h : P.cell ⊆ pipe := by
    cases P with
    | infinite => exact Set.Subset.rfl
    | periodic _ _ => exact fun _ hx => hx.1
  exact ae_restrict_of_ae_restrict_of_subset h (ae_restrict_mem hp.measurableSet)

lemma mul_coord (i : Fin 2) (f : PipeScalar P) :
    ∃ g : PipeScalar P, ∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x := by
  have hm : MemLp (fun x => (x i.castSucc : ℂ) * f x) 2 P.μ := by
    apply (Lp.memLp f).of_le_mul
      ((by fun_prop : Continuous fun x : Point => (x i.castSucc : ℂ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (c := 1)
    filter_upwards [in_pipe P] with x hx
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    fin_cases i
    · change |x 0| ≤ 1
      nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    · change |x 1| ≤ 1
      nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
  exact ⟨_,hm.coeFn_toLp⟩

variable (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
  (hc : ∀ (i : Fin 2) (f g : PipeScalar P), (∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x) →
    ∀ᵐ a ∂axialMeasure P, S g a = coord i (S f a))

include hc in
lemma transport_speed (f g : PipeScalar P) (hg : ∀ᵐ x ∂P.μ, g x = baseFlow x 2 * f x) :
    ∀ᵐ a ∂axialMeasure P, S g a = base (S f a) := by
  obtain ⟨x,hx⟩ := mul_coord 0 f
  obtain ⟨y,hy⟩ := mul_coord 1 f
  obtain ⟨xx,hxx⟩ := mul_coord 0 x
  obtain ⟨yy,hyy⟩ := mul_coord 1 y
  have he : g = f - xx - yy := by
    apply Lp.ext
    filter_upwards [hg,hx,hy,hxx,hyy,Lp.coeFn_sub f xx,Lp.coeFn_sub (f - xx) yy]
      with p h a b c d e l
    simp only [h,l,Pi.sub_apply,e,c,d,a,b,baseFlow,PiLp.single_eq_same,ofReal_sub,ofReal_one,
      ofReal_pow,show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl]
    ring
  rw [he,map_sub,map_sub]
  filter_upwards [hc _ _ _ hx,hc _ _ _ hy,hc _ _ _ hxx,hc _ _ _ hyy,
    Lp.coeFn_sub (S f) (S xx),Lp.coeFn_sub (S f - S xx) (S yy)] with p a b c d e l
  simp only [l,Pi.sub_apply,e,c,d,a,b]
  rfl

include hc in
lemma transport_V {V : Velocity P →L[ℂ] Velocity P} (v : Velocity P)
    (hv : ∀ᵐ x ∂P.μ, V v x = (baseFlow x 2) • v x) :
    ∀ᵐ a ∂axialMeasure P, ∀ j, axial S (V v) a j = base (axial S v a j) := by
  have he (j) : ∀ᵐ x ∂P.μ, comp j (V v) x = baseFlow x 2 * comp j v x := by
    filter_upwards [hv,comp_ae j v,comp_ae j (V v)] with x hx ha hb
    rw [hb,hx,ha,PiLp.smul_apply,smul_eq_mul]
  filter_upwards [axial_comp S (V v),axial_comp S v,
    ae_all_iff.mpr fun j => transport_speed S hc _ _ (he j)] with a h k e
  intro j
  rw [h,k,e]

include hc in
lemma transport_W {W : Velocity P →L[ℂ] Velocity P} (v : Velocity P)
    (hw : ∀ᵐ x ∂P.μ, W v x =
      EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * v x 0 + (x 1 : ℂ) * v x 1))) :
    ∀ᵐ a ∂axialMeasure P, ∀ j, axial S (W v) a j =
      if j = 2 then (2 : ℂ) • shear (axial S v a) else 0 := by
  obtain ⟨x,hx⟩ := mul_coord 0 (comp 0 v)
  obtain ⟨y,hy⟩ := mul_coord 1 (comp 1 v)
  have he (j) : comp j (W v) = if j = 2 then (2 : ℂ) • (x + y) else 0 := by
    apply Lp.ext
    filter_upwards [hw,comp_ae j (W v),comp_ae 0 v,comp_ae 1 v,hx,hy,
      Lp.coeFn_smul (2 : ℂ) (x+y),Lp.coeFn_add x y,Lp.coeFn_zero ℂ 2 P.μ]
      with p h a b c d e l m n
    rw [a,h]
    by_cases hj : j = 2
    · subst j
      rw [if_pos rfl,PiLp.single_eq_same,l,Pi.smul_apply,m,Pi.add_apply,d,e,b,c]
      rfl
    · rw [if_neg hj, n]
      simp [hj]
  filter_upwards [axial_comp S (W v),axial_comp S v,hc _ _ _ hx,hc _ _ _ hy,
    Lp.coeFn_smul (2 : ℂ) (S x + S y),Lp.coeFn_add (S x) (S y),
    Lp.coeFn_zero DiscScalar 2 (axialMeasure P)] with a h k b c d e l
  intro j
  rw [h,he]
  by_cases hj : j = 2
  · simp only [if_pos hj,map_smul,map_add,d,Pi.smul_apply,e,Pi.add_apply,b,c,shear_apply,k]
  · rw [if_neg hj,if_neg hj,map_zero,l]
    rfl

include hc in
lemma transport_force {V W : Velocity P →L[ℂ] Velocity P} (u v : Velocity P)
    (hv : ∀ᵐ x ∂P.μ, V v x = (baseFlow x 2) • v x)
    (hw : ∀ᵐ x ∂P.μ, W u x =
      EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * u x 0 + (x 1 : ℂ) * u x 1)))
    (hz : ∀ᵐ a ∂axialMeasure P, axial S v a = (I * a) • axial S u a) :
    ∀ᵐ a ∂axialMeasure P, axial S (W u - V v) a = force 1 a (axial S u a) := by
  rw [map_sub]
  filter_upwards [hz,transport_V S hc v hv,transport_W S hc u hw,
    Lp.coeFn_sub (axial S (W u)) (axial S (V v))] with a h k l e
  apply PiLp.ext
  intro j
  rw [e,Pi.sub_apply,PiLp.sub_apply,l,k,h,PiLp.smul_apply,map_smul]
  fin_cases j <;> simp [force_zero,force_one,force_two]
  module

end Pipeflow.FourierPipe
