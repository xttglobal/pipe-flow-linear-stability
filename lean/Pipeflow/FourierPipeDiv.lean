/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeTestGradient

/-! Weak solenoidality implies that the trace of the gradient vanishes in the cell. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Set Complex
open scoped ContDiff ComplexConjugate

variable {P : Pipe} {φ : Point → ℂ}

lemma open_derivative (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openCell P) {u v : Velocity P} {i : Fin 3} (h : WeakD True i u v) :
    (∫ x, φ x * comp i v x ∂P.μ) = -∫ x, partialD i φ x * comp i u x ∂P.μ := by
  obtain ⟨ψ,hψ,he⟩ := extend_test hd hk hs
  refine Eq.trans ?_ (((weak_comp h i) ψ hψ (.inl trivial)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_cell P] with x hx
    rw [(he x hx).self_of_nhds]
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_cell P] with x hx
    unfold partialD
    rw [(he x hx).fderiv_eq]

lemma real_partial {η : Point → ℝ} (hd : ContDiff ℝ ∞ η) (x : Point) (i : Fin 3) :
    conj (partialD i (Complex.ofReal ∘ η) x) = partialD i (Complex.ofReal ∘ η) x := by
  have he := (ofRealCLM.hasFDerivAt.comp x ((hd.differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (Complex.ofReal ∘ η) x = ofRealCLM.comp (fderiv ℝ η x) at he
  rw [partialD,he,ContinuousLinearMap.comp_apply]
  exact conj_ofReal _

lemma test_div (u : Velocity P) (d : Fin 3 → Velocity P) (hu : Solenoidal u)
    (hd : ∀ i, WeakD True i u (d i)) (η : Point → ℝ)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ openCell P) :
    ∫ x, η x • (∑ i, comp i (d i) : PipeScalar P) x ∂P.μ = 0 := by
  let φ := Complex.ofReal ∘ η
  have hφ : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp hη
  have hK : HasCompactSupport φ := hk.comp_left Complex.ofReal_zero
  have hS : tsupport φ ⊆ openCell P := (tsupport_comp_subset Complex.ofReal_zero η).trans hs
  obtain ⟨g,hg,hG⟩ := smooth_gradient hφ hK hS
  have ht : (∫ x, η x • (∑ i, comp i (d i) : PipeScalar P) x ∂P.μ) =
      ∑ i, ∫ x, φ x * comp i (d i) x ∂P.μ := by
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => comp i (d i)] with x hx
      rw [hx,Complex.real_smul,Finset.mul_sum]
      rfl
    · have hm : MemLp φ 2 P.μ := (hφ.continuous.memLp_of_hasCompactSupport hK).restrict _
      exact fun i _ => hm.integrable_mul (Lp.memLp (comp i (d i)))
  rw [ht]
  simp_rw [fun i => open_derivative hφ hK hS (hd i),Finset.sum_neg_distrib,neg_eq_zero]
  rw [← integral_finsetSum]
  · refine Eq.trans ?_ (hu g hg)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG,ae_all_iff.mpr fun j => comp_ae j u] with x he hf
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.inner_apply,he,hf,real_partial hη,mul_comm]
  · intro i _
    have hm : MemLp (partialD i φ) 2 P.μ :=
      ((continuous_partial hφ i).memLp_of_hasCompactSupport
        (hK.fderiv_apply ℝ (Pi.single i 1))).restrict _
    exact hm.integrable_mul (Lp.memLp (comp i u))

lemma solenoidal_div (u : Velocity P) (d : Fin 3 → Velocity P) (hu : Solenoidal u)
    (hd : ∀ i, WeakD True i u (d i)) :
    comp 0 (d 0) + comp 1 (d 1) + comp 2 (d 2) = 0 := by
  let v := ∑ i, comp i (d i)
  have hi : LocallyIntegrable v P.μ := by
    letI : IsLocallyFiniteMeasure P.μ := by unfold Pipe.μ; infer_instance
    exact (Lp.memLp v).locallyIntegrable (by norm_num)
  have he := (open_cell P).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrableOn _) (test_div u d hu hd)
  suffices v = 0 by simpa only [v,Fin.sum_univ_three] using this
  apply Lp.ext
  filter_upwards [he,ae_cell P,Lp.coeFn_zero ℂ 2 P.μ] with x h hx e using (h hx).trans e.symm

end Pipeflow.FourierPipe
