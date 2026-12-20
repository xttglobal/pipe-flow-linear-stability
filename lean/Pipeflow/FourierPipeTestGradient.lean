/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipePeriod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Ordinary gradients of smooth functions compactly supported in an open cell
are among the gradients in the definition of solenoidality. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Set
open scoped ContDiff

variable {P : Pipe} {φ : Point → ℂ}

lemma continuous_partial (hd : ContDiff ℝ ∞ φ) (i : Fin 3) : Continuous (partialD i φ) :=
  (hd.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const

lemma smooth_partial (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ P.cell) (ψ : Point → ℂ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) :
    (∫ x, ψ x * partialD i φ x ∂P.μ) = -∫ x, partialD i ψ x * φ x ∂P.μ := by
  let v : Point := Pi.single i 1
  have hk' : HasCompactSupport (partialD i φ) := hk.fderiv_apply ℝ v
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ψ) (g := φ) (v := v)
    (((continuous_partial hψ i).mul hd.continuous).integrable_of_hasCompactSupport hk.mul_left)
    ((hψ.continuous.mul (continuous_partial hd i)).integrable_of_hasCompactSupport hk'.mul_left)
    ((hψ.continuous.mul hd.continuous).integrable_of_hasCompactSupport hk.mul_left)
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hd.differentiable (by simp) x)
  unfold Pipe.μ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hi
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun ht => hx (hs ht)),mul_zero]
  · intro x hx
    have ht : x ∉ tsupport (partialD i φ) :=
      fun he => hx (hs (tsupport_fderiv_apply_subset ℝ v he))
    rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]

lemma smooth_gradient (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openCell P) :
    ∃ g : Velocity P, Gradient g ∧ ∀ᵐ x ∂P.μ, ∀ i, g x i = partialD i φ x := by
  let G : Point → Vector3 := fun x => WithLp.toLp 2 fun i => partialD i φ x
  have hG : Continuous G := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi (fun i => continuous_partial hd i))
  have hKG : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport φ) from hk)
    intro x hx
    by_contra ht
    apply hx
    apply PiLp.ext
    intro i
    have he : x ∉ tsupport (partialD i φ) :=
      fun h => ht (tsupport_fderiv_apply_subset ℝ (Pi.single i 1) h)
    exact image_eq_zero_of_notMem_tsupport (f := partialD i φ) he
  have hm : MemLp G 2 P.μ := (hG.memLp_of_hasCompactSupport hKG).restrict _
  have hp : MemLp φ 2 P.μ := (hd.continuous.memLp_of_hasCompactSupport hk).restrict _
  refine ⟨hm.toLp G, ⟨hp.toLp φ, ?_⟩, ?_⟩
  · intro ψ hψ _ i
    refine Eq.trans ?_ ((smooth_partial hd hk (hs.trans (open_cell_subset P)) ψ hψ.1 i).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx using congrArg (partialD i ψ x * ·) hx.symm
  · filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    exact fun _ => rfl

end Pipeflow.FourierPipe
