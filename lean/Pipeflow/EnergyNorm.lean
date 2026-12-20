/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # A crossing test for a positive compact inverse -/

namespace Pipeflow.EnergyNorm
open Set Complex
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : E →L[ℂ] E}

/-- At a positive norm, the compact positive inverse has a top eigenvector. -/
theorem top (hp : K.IsPositive) (hc : IsCompactOperator K) (hn : 0 < ‖K‖) :
    ∃ f, f ≠ 0 ∧ K f = (‖K‖ : ℂ) • f := by
  haveI : Nontrivial (E →L[ℂ] E) := ⟨K, 0, norm_pos_iff.mp hn⟩
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive K).mpr hp)
  have hm : (‖K‖ : ℂ) ∈ spectrum ℂ K := spectrum.algebraMap_mem ℂ hs
  obtain ⟨f,h⟩ := ((hc.hasEigenvalue_iff_mem_spectrum (ofReal_ne_zero.mpr hn.ne')).mpr hm).exists_hasEigenvector
  exact ⟨f,h.2,h.apply_eq_smul⟩

private lemma upper (K : E →L[ℂ] E) (u : E) :
    (⟪K u,u⟫_ℂ).re ≤ ‖K‖*‖u‖^2 := by
  rw [sq, ← mul_assoc]
  exact (re_inner_le_norm (𝕜 := ℂ) (K u) u).trans
    (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg _))

/-- Test positivity on f − d K f. This gives a lower bound on the inverse
form on its range, without a spectral expansion. -/
theorem cost (hp : K.IsPositive) {d : ℝ} (hd : 0 < d) (hb : d*‖K‖ ≤ 1) (f : E) :
    d * ‖K f‖^2 ≤ (⟪K f,f⟫_ℂ).re := by
  have h : 0 ≤ (⟪K (f - (d:ℂ) • K f), f - (d:ℂ) • K f⟫_ℂ).re :=
    hp.re_inner_nonneg_left _
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right,
    hp.inner_left_eq_inner_right (K f) f, conj_ofReal] at h
  have hu := mul_le_mul_of_nonneg_left (upper K (K f)) (sq_nonneg d)
  have hv := mul_le_mul_of_nonneg_right hb (mul_nonneg hd.le (sq_nonneg ‖K f‖))
  have he : (⟪K f,K f⟫_ℂ).re = ‖K f‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, he] at h
  linarith only [h,hu,hv]

/-- The only eigenvalue tests needed are a vertical interval at zero and
a single horizontal level across the parameter interval. -/
theorem crossing {A T L : ℝ} (ha : 0 ≤ A) (ht : L < T) (F : ℝ → E →L[ℂ] E)
    (hf : ContinuousOn F (Icc 0 A))
    (hp : ∀ b ∈ Icc 0 A, (F b).IsPositive)
    (hc : ∀ b ∈ Icc 0 A, IsCompactOperator (F b))
    (hcheck : ∀ b ∈ Icc 0 A, ∀ t, L ≤ t → t < T → (b = 0 ∨ t = L) →
      ∀ f, f ≠ 0 → F b f = (((T-t)⁻¹:ℝ):ℂ) • f → False) :
    ∀ f, (T-L) * ‖F A f‖^2 ≤ (⟪F A f,f⟫_ℂ).re := by
  have hd := sub_pos.mpr ht
  have h0 : 0 ∈ Icc (0:ℝ) A := left_mem_Icc.mpr ha
  have start : (T-L)*‖F 0‖ < 1 := by
    by_contra! hn
    have hpos : 0 < ‖F 0‖ :=
      pos_of_mul_pos_right (zero_lt_one.trans_le hn) hd.le
    obtain ⟨f,hne,he⟩ := top (hp 0 h0) (hc 0 h0) hpos
    have hi : ‖F 0‖⁻¹ ≤ T-L := (inv_le_iff_one_le_mul₀ hpos).mpr hn
    exact hcheck 0 h0 (T-‖F 0‖⁻¹) (by linarith only [hi]) (sub_lt_self _ (inv_pos.mpr hpos)) (.inl rfl) f hne
      (by rwa [sub_sub_cancel, inv_inv])
  apply cost (hp A (right_mem_Icc.mpr ha)) hd
  by_contra! h
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc ha
    (continuousOn_const.mul hf.norm : ContinuousOn (fun b => (T-L)*‖F b‖) (Icc 0 A))
    (show (1:ℝ) ∈ Icc _ _ from ⟨start.le,h.le⟩)
  change (T-L)*‖F b‖ = 1 at he
  have hpos := pos_of_mul_pos_right (show 0 < (T-L)*‖F b‖ by rw [he]; exact zero_lt_one) hd.le
  obtain ⟨f,hne,hf'⟩ := top (hp b hb) (hc b hb) hpos
  exact hcheck b hb L le_rfl ht (.inr rfl) f hne (by rwa [← eq_inv_of_mul_eq_one_right he])

end Pipeflow.EnergyNorm
