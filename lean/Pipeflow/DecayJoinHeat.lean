/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinPoisson
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # The heat spectrum controls the scalar Dirichlet form -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal Graph

variable {R b : ℝ} {n : ℤ}

private lemma norm_eigen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hc : IsCompactOperator K) (hs : K.IsSymmetric)
    (hne : K ≠ 0) : ∃ μ : ℂ, ‖μ‖ = ‖K‖ ∧ μ ≠ 0 ∧ ∃ f, f ≠ 0 ∧ K f = μ • f := by
  haveI : Nontrivial E := by
    by_contra! h
    exact hne (Subsingleton.elim _ _)
  obtain ⟨μ, hμ, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius K
  rw [K.spectralRadius_eq_nnnorm hs.isSelfAdjoint, ENNReal.coe_inj] at he
  have hn : ‖μ‖ = ‖K‖ := congrArg Subtype.val he
  have hm := norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hne))
  obtain ⟨f,hf⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hm).mpr hμ).exists_hasEigenvector
  exact ⟨μ, hn, hm, f, hf.2, hf.apply_eq_smul⟩

private lemma heat_bound (hR : 0 < R) (hb : ∀ a n z, Eigen R a n z → z.re ≤ b)
    (K : angular n →L[ℂ] angular n) (hc : IsCompactOperator K) (hs : K.IsSymmetric)
    (hK : ∀ f, ∃ g h, jet DiscD (K f).val g h (-f.val)) :
    (-b*R) * ‖K‖ ≤ 1 := by
  letI : CompleteSpace (angular n) := completeSpace_coe_iff_isComplete.mpr
    (closed_angular n).isComplete
  by_cases hn : K = 0
  · rw [hn, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact zero_le_one
  obtain ⟨μ,hm,hμ,f,hf,he⟩ := norm_eigen K hc hs hn
  obtain ⟨g,h,hj⟩ := hK f
  have hx : (K f).val ≠ 0 := fun h => (smul_ne_zero hμ hf) (he.symm.trans (Subtype.ext h))
  have hz := hb _ _ _ (heat_eigen (R := R) (K f).property hx hj (congrArg Subtype.val he) hμ)
  rw [neg_re] at hz
  have hy := (neg_le.mp hz).trans (re_le_norm _)
  rw [norm_inv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR, hm] at hy
  have hpos : 0 < ‖K‖ := hm ▸ norm_pos_iff.mpr hμ
  rw [← one_div, le_div_iff₀ (mul_pos hpos hR)] at hy
  linarith only [hy]

private lemma form_bound {t : ℝ} {f g h p q v : DiscScalar}
    (ht : 0 < t) (he : inner ℂ f f = inner ℂ p g + inner ℂ q h)
    (hd : inner ℂ f v = inner ℂ p p + inner ℂ q q) (hv : t * ‖v‖ ≤ ‖f‖) :
    t * ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  have hy : ‖f‖ ^ 2 ≤ ‖p‖ * ‖g‖ + ‖q‖ * ‖h‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he, map_add]
    exact add_le_add (re_inner_le_norm _ _) (re_inner_le_norm _ _)
  have hm : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖f‖ * ‖v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← map_add, ← hd]
    exact re_inner_le_norm _ _
  have hb : t * (‖p‖ ^ 2 + ‖q‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hm ht.le, mul_le_mul_of_nonneg_left hv (norm_nonneg f)]
  linarith only [mul_le_mul_of_nonneg_left hb ht.le, mul_le_mul_of_nonneg_left hy ht.le,
    sq_nonneg (‖g‖ - t * ‖p‖), sq_nonneg (‖h‖ - t * ‖q‖)]

/-- Each scalar sector is tested separately. Its inverse has a largest
eigenvalue in modulus, and the associated heat mode belongs to the pipe
spectrum at zero axial frequency. -/
lemma scalar_rate (hR : 0 < R) (hb : ∀ a n z, Eigen R a n z → z.re ≤ b)
    (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
      ∀ i, DiscD True i u v → inner ℂ f v = -inner ℂ (![g,h] i) u)
    (hs : ∀ f : DiscVector, ∀ g : DiscScalar, (∃ d : Grad, ∀ i, DiscD False i g (d i)) →
      total g = 0 → ∃! z, normalized f g z)
    (hl : IsCompactOperator (low n)) (f : DiscScalar) (d : Fin 2 → DiscScalar)
    (hf : f ∈ angular n) (hd : ∀ i, DiscD True i f (d i)) :
    (-b*R)*‖f‖^2 ≤ ‖d 0‖^2 + ‖d 1‖^2 := by
  rcases le_or_gt (-b*R) 0 with ht | ht
  · exact (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)).trans (by positivity)
  obtain ⟨K,hc,hK⟩ := scalar_inverse hs n hl
  have hsym : K.IsSymmetric := by
    intro u v
    obtain ⟨g,h,hu⟩ := hK u
    obtain ⟨i,j,hv⟩ := hK v
    have e := lap_symm ibp hu hv
    rw [inner_neg_left, inner_neg_right, neg_inj] at e
    exact e.symm
  let x : angular n := ⟨f,hf⟩
  obtain ⟨p,q,hj⟩ := hK x
  have he := lap_pair ibp hj (hd 0) (hd 1)
  have hp := lap_pair ibp hj hj.1 hj.2.1
  rw [inner_neg_left, neg_inj] at he hp
  refine form_bound ht he hp ?_
  change (-b*R)*‖K x‖ ≤ ‖x‖
  exact (mul_le_mul_of_nonneg_left (K.le_opNorm x) ht.le).trans (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (heat_bound hR hb K hc hsym hK))

end Pipeflow.DecayWork
