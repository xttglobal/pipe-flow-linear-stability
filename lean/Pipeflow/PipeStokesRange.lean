/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # The range of a positive self-adjoint operator after a real shift -/

noncomputable section
namespace Pipeflow.Stokes
open scoped InnerProductSpace NNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Write self-adjointness as equality of the graph and the adjoint graph.
The estimate makes the second projection of the graph a closed embedding.
Self-adjointness then eliminates the orthogonal complement of its image. -/
private lemma onto (B : Submodule ℂ (H × H))
    (ha : ∀ u f, (u,f) ∈ B ↔ ∀ v g, (v,g) ∈ B → ⟪v,f⟫_ℂ = ⟪g,u⟫_ℂ)
    (hb : ∀ u f, (u,f) ∈ B → ‖u‖ ≤ ‖f‖) (f : H) : ∃ u, (u,f) ∈ B := by
  have hc : IsClosed (B : Set (H × H)) := by
    have he : (B : Set (H × H)) =
        ⋂ v : H, ⋂ g : H, ⋂ _ : (v,g) ∈ B, {p | ⟪v,p.2⟫_ℂ = ⟪g,p.1⟫_ℂ} := by
      ext ⟨u,w⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
      exact ha u w
    rw [he]
    exact isClosed_iInter fun v => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  letI : CompleteSpace B := hc.completeSpace_coe
  let F := (ContinuousLinearMap.snd ℂ H H).comp B.subtypeL
  have hl : AntilipschitzWith 1 F := by
    apply F.antilipschitz_of_bound
    intro x
    rw [NNReal.coe_one, one_mul]
    exact max_le (hb _ _ x.property) le_rfl
  have hr : IsClosed (F.range : Set H) := hl.isClosed_range F.uniformContinuous
  have ht : F.range = ⊤ := by
    rw [← hr.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff]
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h : (x,(0 : H)) ∈ B := (ha _ _).mpr fun v g hv => by
      rw [inner_zero_right]
      exact (hx g ⟨⟨(v,g),hv⟩,rfl⟩).symm
    exact norm_le_zero_iff.mp ((hb _ _ h).trans_eq norm_zero)
  obtain ⟨x,rfl⟩ := show f ∈ F.range from ht.symm ▸ Submodule.mem_top
  exact ⟨x.val.1,x.property⟩

theorem range (A : Submodule ℂ (H × H))
    (ha : ∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ)
    (hp : ∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re)
    {c : ℝ} (hc : 1 ≤ c) (f : H) :
    ∃ u, (u,f - (c:ℂ) • u) ∈ A := by
  let T := (LinearMap.fst ℂ H H).prod (LinearMap.snd ℂ H H - (c:ℂ) • LinearMap.fst ℂ H H)
  let B := A.comap T
  have hB (u g : H) : (u,g) ∈ B ↔ (u,g - (c:ℂ) • u) ∈ A := Iff.rfl
  apply onto B _ _ f
  · intro u g
    rw [hB, ha]
    constructor
    · intro h v y hv
      have hh := h v _ ((hB _ _).mp hv)
      simpa only [inner_sub_right, inner_sub_left, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, sub_left_inj] using hh
    · intro h v y hv
      have hh := h v (y + (c:ℂ) • v) ((hB _ _).mpr (by simpa using hv))
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal] at hh
      rw [inner_sub_right, inner_smul_right, hh, add_sub_cancel_right]
  · intro u g hu
    have h := hp _ _ ((hB _ _).mp hu)
    have he : (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    simp only [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he] at h
    rcases (norm_nonneg u).eq_or_lt with h0|h0
    · rw [← h0]; exact norm_nonneg _
    apply le_of_mul_le_mul_left _ h0
    have hb : (⟪u,g⟫_ℂ).re ≤ ‖u‖ * ‖g‖ := re_inner_le_norm (𝕜 := ℂ) u g
    linarith only [hb, h, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)]

end Pipeflow.Stokes
