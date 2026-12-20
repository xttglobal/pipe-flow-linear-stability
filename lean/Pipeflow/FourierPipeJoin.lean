/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeWeak
import Pipeflow.FourierPipeDrift
import Pipeflow.FourierPipeModes

/-! Join the two transforms with the weak generator identity. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex

variable {P : Pipe}

lemma second_z (u v w : Vel) (a : ℝ)
    (h : v = (I * a) • u) (k : w = (I * a) • v) :
    w = -((a : ℂ)^2 • u) := by
  rw [k,h,smul_smul,mul_mul_mul_comm,I_mul_I,neg_one_mul,neg_smul,pow_two]

lemma balance (T : Velocity P →ₗᵢ[ℂ] Lp Vel 2 (axialMeasure P))
    (R : ℝ) (z : ℂ) (u g b c d e : Velocity P)
    (hz : ∀ᵐ a ∂axialMeasure P, T d a = -((a : ℂ)^2 • T u a))
    (he : ∀ᵐ a ∂axialMeasure P, T e a = force 1 a (T u a)) :
    ∀ᵐ a ∂axialMeasure P,
      z • T u a - T (z • u - g) a + T ((R⁻¹ : ℝ) • (b + c + d) + e - g) a =
        (R : ℂ)⁻¹ • (T b a + T c a - (a : ℂ)^2 • T u a) + force 1 a (T u a) := by
  erw [← Complex.coe_smul,ofReal_inv,map_sub,map_smul,map_sub,map_add,map_smul,map_add,map_add]
  let r := (R : ℂ)⁻¹
  filter_upwards [hz,he,Lp.coeFn_add (T b) (T c),Lp.coeFn_add (T b + T c) (T d),
    Lp.coeFn_smul r (T b + T c + T d),Lp.coeFn_add (r • (T b + T c + T d)) (T e),
    Lp.coeFn_sub (r • (T b + T c + T d) + T e) (T g),Lp.coeFn_smul z (T u),
    Lp.coeFn_sub (z • T u) (T g)] with a h k h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [r] at h₃ h₄ h₅
  simp only [h₇,h₅,Pi.sub_apply,h₆,h₄,Pi.add_apply,h₃,Pi.smul_apply,h₂,h₁,h,k]
  rw [sub_eq_add_neg (T b a + T c a) _]
  abel

/-- The two-dimensional derivative witnesses and the pressure are recovered for each
axial frequency before taking the angular coefficients. -/
lemma joined
    (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
    (hx : ∀ (w : Prop) (i : Fin 2) (f g : PipeScalar P), ScalarD w i.castSucc f g →
      ∀ᵐ a ∂axialMeasure P, DiscD w i (S f a) (S g a))
    (hz : ∀ f g : PipeScalar P, ScalarD False 2 f g →
      ∀ᵐ a ∂axialMeasure P, S g a = (I * a) • S f a)
    (hc : ∀ (i : Fin 2) (f g : PipeScalar P), (∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x) →
      ∀ᵐ a ∂axialMeasure P, S g a = coord i (S f a))
    (hdiv : ∀ (u : Velocity P) (d : Fin 3 → Velocity P), Solenoidal u →
      (∀ i, WeakD True i u (d i)) → comp 0 (d 0) + comp 1 (d 1) + comp 2 (d 2) = 0)
    (hcl : ∀ a, IsClosed (gradients a : Set Vel))
    (R : ℝ) (u g : Velocity P) (hg : Generator R u g) (z : ℂ) :
    ∀ᵐ a ∂axialMeasure P, ∀ n : ℤ, ForcedMode R a n z
      (project n (axial S u a)).ofLp (project n (axial S (z • u - g) a)).ofLp := by
  obtain ⟨V,W,_,_,hv,hw⟩ := driftFields P
  obtain ⟨d,dd,hd,hdd,he⟩ := (generator_projected (R := R)
    (⟨u,hg.1⟩ : solenoidalSpace P) ⟨g,hg.2.1⟩ hv hw).mp hg
  have he' : g = (helmholtz P ((R⁻¹ : ℝ) • (∑ i, dd i i) - V (d 2) + W u)).val :=
    congrArg Subtype.val he
  let v := (R⁻¹ : ℝ) • (dd 0 0 + dd 1 1 + dd 2 2) + (W u - V (d 2))
  have he'' : g = (helmholtz P v).val := by
    rw [he', Fin.sum_univ_three]
    unfold v
    congr 2
    abel
  have hp : ∀ᵐ a ∂axialMeasure P, axial S (v - g) a ∈ gradients a := by
    rw [he'']
    exact projected_gradient _ hcl (transform_gradient S hx hz) v
  have h₁ : ∀ᵐ a ∂axialMeasure P, axial S (d 2) a = (I * a) • axial S u a :=
    longitudinal S hz (hd 2)
  have h₂ : ∀ᵐ a ∂axialMeasure P, axial S (dd 2 2) a = -((a : ℂ)^2 • axial S u a) := by
    filter_upwards [h₁,longitudinal S hz (hdd 2 2)] with a h k using second_z _ _ _ a h k
  have hb := balance _ R z u g (dd 0 0) (dd 1 1) _ _ h₂ (transport_force S hc u _ (hv _) (hw _) h₁)
  have ht (i : Fin 2) := transverse S hx (i := i) (hd i.castSucc)
  have htt (i k : Fin 2) := transverse S hx (i := k) (hdd i.castSucc k.castSucc)
  filter_upwards [hp,h₁,hb,ae_all_iff.mpr ht,ae_all_iff.mpr fun i => ae_all_iff.mpr (htt i),
    transform_div S d (hdiv u d hg.1 hd)] with a h k b t tt e
  obtain ⟨p,hdp,hep⟩ := mem_gradients.mp h
  intro n
  refine angular_modes R a n z _ _ _ p (fun i => axial S (d i.castSucc) a)
    (fun i j => axial S (dd i.castSucc j.castSucc) a) t tt hdp hep ?_ b
  rw [k,PiLp.smul_apply] at e
  exact e

lemma apply_joined
    (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
    (R : ℝ) (u g : Velocity P) (z : ℂ)
    (h : ∀ᵐ a ∂axialMeasure P, ∀ n : ℤ, ForcedMode R a n z
      (project n (axial S u a)).ofLp (project n (axial S (z • u - g) a)).ofLp) :
    ∃ U F : ℝ × ℤ → DiscVector, Integrable (fun q => discSize (U q) ^ 2) (frequencyMeasure P) ∧
      Integrable (fun q => discSize (F q) ^ 2) (frequencyMeasure P) ∧
      (∫ q, discSize (U q) ^ 2 ∂frequencyMeasure P) = ‖u‖^2 ∧
      (∫ q, discSize (F q) ^ 2 ∂frequencyMeasure P) = ‖z • u - g‖^2 ∧
      ∀ᵐ q ∂frequencyMeasure P, ForcedMode R q.1 q.2 z (U q) (F q) := by
  obtain ⟨hi,hu⟩ := product_parseval (axial S u)
  obtain ⟨hj,hf⟩ := product_parseval (axial S (z • u - g))
  rw [LinearIsometry.norm_map] at hu hf
  exact ⟨fun q => (project q.2 (axial S u q.1)).ofLp,
    fun q => (project q.2 (axial S (z • u - g) q.1)).ofLp,
    hi,hj,hu,hf,lift_ae h⟩

end Pipeflow.FourierPipe
