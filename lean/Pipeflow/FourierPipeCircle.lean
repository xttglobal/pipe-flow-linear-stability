/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeRotation

/-!
Adapted from OAI/Dynamics/TriangleBilliards/CircleFourier.lean
in openai/math, directory lean (Apache-2.0), revision
d8a83e95f2784780115951f4e26343f0de305676. Here the action is the explicit
disc action. The last step uses the Fourier series of its autocorrelation.
-/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Filter Complex Modal Real
open scoped ComplexConjugate

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma orbit_cont (u : Vel) : Continuous (fun θ : Angle => act (angle θ) u) :=
  continuous_angle (act_periodic u) (act_cont u)

lemma scalar_cont (f : DiscScalar) : Continuous (fun θ : Angle => pull (angle θ) f) :=
  continuous_angle (pull_periodic f) (pull_cont f)

lemma weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Angle → E} (hf : Continuous f) (n : ℤ) :
    Integrable (fun θ => fourier (-n) θ • f θ) AddCircle.haarAddCircle :=
  (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).fourier_smul _

lemma map_coeff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : Angle → E} (hf : Continuous f) (n : ℤ) :
    L (fourierCoeff f n) = fourierCoeff (fun θ => L (f θ)) n := by
  rw [fourierCoeff, ← L.integral_comp_comm (weighted hf n)]
  simp only [map_smul, fourierCoeff]

lemma coeff_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : Angle → E) (n : ℤ) (φ : Angle) :
    fourierCoeff (fun θ => f (φ+θ)) n = fourier n φ • fourierCoeff f n := by
  unfold fourierCoeff
  rw [← integral_add_left_eq_self (μ := AddCircle.haarAddCircle)
    (fun θ => fourier (-n) θ • f θ) φ, ← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  have he : fourier (-n) (φ+θ) = fourier (-n) φ * fourier (-n) θ := by
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  change fourier (-n) θ • f (φ+θ) = fourier n φ • (fourier (-n) (φ+θ) • f (φ+θ))
  rw [he, smul_smul, ← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero, one_mul]

def project (n : ℤ) : Vel →L[ℂ] Vel :=
  LinearMap.mkContinuous
    { toFun := fun u => fourierCoeff (fun θ : Angle => act (angle θ) u) n
      map_add' := fun u v => by
        change (∫ θ : Angle, fourier (-n) θ • act (angle θ) (u+v) ∂AddCircle.haarAddCircle) = _
        simp_rw [map_add, smul_add]
        exact integral_add (weighted (orbit_cont u) n) (weighted (orbit_cont v) n)
      map_smul' := fun c u => by
        change (∫ θ : Angle, fourier (-n) θ • act (angle θ) (c • u) ∂AddCircle.haarAddCircle) = _
        simp_rw [map_smul, smul_comm (fourier (-n) _) c]
        exact integral_smul c _ }
    1 (fun u => by
      have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (C := ‖u‖) (f := fun θ : Angle => fourier (-n) θ • act (angle θ) u)
        (Eventually.of_forall fun θ => by
          rw [norm_smul, fourier_apply, Circle.norm_coe, act_norm, one_mul])
      simpa [Measure.real, fourierCoeff] using! h)

lemma project_apply (n : ℤ) (u : Vel) :
    project n u = fourierCoeff (fun θ : Angle => act (angle θ) u) n := rfl

lemma project_eigen (n : ℤ) (u : Vel) (φ : Angle) :
    act (angle φ) (project n u) = fourier n φ • project n u := by
  rw [project_apply, map_coeff _ (orbit_cont u)]
  simp_rw [← act_shift]
  exact coeff_shift (fun θ => act (angle θ) u) n φ

lemma project_type (n : ℤ) (u : Vel) (p : DiscScalar) :
    ModeType n (project n u).ofLp (fourierCoeff (fun θ => pull (angle θ) p) n) := by
  apply mode_of_sector
  · apply mem_sector.mpr
    intro t
    have ht := project_eigen n u t
    rw [fourier_chi, periodic_angle (act_periodic _)] at ht
    exact ht
  intro t
  rw [← periodic_angle (pull_periodic _) t, map_coeff _ (scalar_cont p)]
  simp_rw [← pull_shift]
  rw [← fourier_chi]
  exact coeff_shift (fun θ => pull (angle θ) p) n (t : Angle)

lemma act_adjoint (θ : Angle) (u v : Vel) :
    inner ℂ (act (angle θ) u) v = inner ℂ u (act (angle (-θ)) v) := by
  rw [← act_inner (angle θ) u (act (angle (-θ)) v), ← act_shift, add_neg_cancel]
  have h : act (angle 0) v = v := by
    simpa only [AddCircle.coe_zero, act_id] using periodic_angle (act_periodic v) 0
  rw [h]

lemma project_adjoint (n : ℤ) (u v : Vel) :
    inner ℂ (project n u) v = inner ℂ u (project n v) := by
  rw [project_apply, project_apply, ← inner_conj_symm (𝕜 := ℂ) _ v]
  change conj ((innerSL ℂ v) _) = (innerSL ℂ u) _
  rw [map_coeff _ (orbit_cont u), map_coeff _ (orbit_cont v), fourierCoeff, fourierCoeff,
    ← integral_conj]
  simp only [show ∀ x y : Vel, innerSL ℂ x y = inner ℂ x y from fun _ _ => rfl, smul_eq_mul]
  rw [← integral_neg_eq_self (fun θ : Angle =>
    fourier (-n) θ * inner ℂ u (act (angle θ) v)) AddCircle.haarAddCircle]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only
  rw [map_mul, inner_conj_symm, act_adjoint]
  simp only [fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

lemma project_mul (j k : ℤ) (u : Vel) :
    project j (project k u) = if j = k then project k u else 0 := by
  rw [project_apply j, fourierCoeff]
  simp_rw [project_eigen, smul_smul]
  rw [integral_smul_const]
  have he : (∫ θ : Angle, fourier (-j) θ * fourier k θ ∂AddCircle.haarAddCircle) =
      if j = k then (1 : ℂ) else 0 := by
    change fourierCoeff (fourier k) j = _
    rw [fourierCoeff_fourier]
    simp [Pi.single_apply]
  rw [he]
  split_ifs <;> simp

lemma projection_inner_self (j : ℤ) (u : Vel) :
    inner ℂ u (project j u) = (‖project j u‖ ^ 2 : ℝ) := by
  have h : project j (project j u) = project j u := by rw [project_mul, if_pos rfl]
  conv_lhs => rw [← h, ← project_adjoint]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

lemma bessel (u : Vel) (s : Finset ℤ) :
    ∑ j ∈ s, ‖project j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hn : ‖∑ j ∈ s, project j u‖ ^ 2 = ∑ j ∈ s, ‖project j u‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner]
    change (∑ j ∈ s, inner ℂ (project j u) (∑ k ∈ s, project k u)).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem j hj]
    · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    · intro k _ hk
      rw [project_adjoint, project_mul, if_neg (Ne.symm hk), inner_zero_right]
  have hs := norm_sub_sq (𝕜 := ℂ) u (∑ j ∈ s, project j u)
  rw [hn] at hs
  have hi : (inner ℂ u (∑ j ∈ s, project j u)).re = ∑ j ∈ s, ‖project j u‖ ^ 2 := by
    rw [inner_sum]
    simp_rw [projection_inner_self]
    simp only [Complex.re_sum, Complex.ofReal_re]
  change ‖u - ∑ j ∈ s, project j u‖ ^ 2 =
    ‖u‖ ^ 2 - 2 * (inner ℂ u (∑ j ∈ s, project j u)).re + _ at hs
  rw [hi] at hs
  linarith [sq_nonneg ‖u - ∑ j ∈ s, project j u‖]

/-- Evaluate the absolutely convergent Fourier series of the
autocorrelation at the identity rotation. -/
lemma angular_parseval (u : Vel) : HasSum (fun n : ℤ => ‖project n u‖ ^ 2) (‖u‖ ^ 2) := by
  let f : C(Angle, ℂ) := ⟨fun θ => inner ℂ u (act (angle θ) u),
    continuous_const.inner (orbit_cont u)⟩
  have hf : fourierCoeff f = fun n => ((‖project n u‖ ^ 2 : ℝ) : ℂ) := by
    ext n : 1
    rw [← projection_inner_self, project_apply]
    exact (map_coeff (innerSL ℂ u) (orbit_cont u) n).symm
  have hs : Summable (fourierCoeff f) := by
    rw [hf, Complex.summable_ofReal]
    exact summable_of_sum_le (fun _ => sq_nonneg _) (bessel u)
  have hz : act (angle 0) u = u := by
    simpa only [AddCircle.coe_zero, act_id] using periodic_angle (act_periodic u) 0
  have h0 : f 0 = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    simp [f, hz, inner_self_eq_norm_sq_to_K]
  have h := has_pointwise_sum_fourier_series_of_summable hs 0
  rw [h0, hf] at h
  simpa only [fourier_eval_zero, smul_eq_mul, mul_one, Complex.hasSum_ofReal] using h

end Pipeflow.FourierPipe
