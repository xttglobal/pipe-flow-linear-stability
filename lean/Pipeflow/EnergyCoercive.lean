/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyShift
import Pipeflow.EnergyNorm

/-! # Coercivity of the energy problem above the shear norm -/

noncomputable section
namespace Pipeflow.EnergyProof
open Graph Modal Complex
open scoped InnerProductSpace Ring

variable {n : ℤ}

private lemma self_im (u : Vel) : (⟪u,u⟫_ℂ).im = 0 :=
  inner_self_im (𝕜 := ℂ) u

lemma shift_coercive {u l p f : Vel} {a : ℝ}
    (he : drive u + (81:ℂ) • f = (a:ℂ)^2 • u - l + p)
    (hl : (⟪l,u⟫_ℂ).re ≤ 0) (hi : (⟪l,u⟫_ℂ).im = 0)
    (hp : ⟪p,u⟫_ℂ = 0) :
    ‖u‖^2 ≤ (⟪u,f⟫_ℂ).re ∧ (⟪u,f⟫_ℂ).im = 0 := by
  have hu : (⟪shearOp u,u⟫_ℂ).re ≤ ‖shearOp‖*‖u‖^2 := by
    rw [sq, ← mul_assoc]
    exact (re_inner_le_norm (𝕜 := ℂ) (shearOp u) u).trans
      (mul_le_mul_of_nonneg_right (shearOp.le_opNorm u) (norm_nonneg _))
  have h := congrArg (fun v : Vel => ⟪v,u⟫_ℂ) he
  change ⟪(81:ℂ) • shearOp u - (↑(81*shift):ℂ) • u + (81:ℂ) • f,u⟫_ℂ = _ at h
  simp only [inner_add_left, inner_sub_left, inner_smul_left, hp, add_zero,
    map_ofNat, map_pow, conj_ofReal] at h
  have num_re : (81:ℂ).re = 81 := by norm_num
  have num_im : (81:ℂ).im = 0 := by norm_num
  have hr := congrArg re h
  have hm := congrArg im h
  rw [← inner_conj_symm, conj_re, conj_im]
  rw [← ofReal_pow] at hr hm
  simp only [shift, add_re, sub_re, mul_re, ofReal_re, ofReal_im, num_re, num_im,
    zero_mul, sub_zero, real_self] at hr
  simp only [add_im, sub_im, mul_im, ofReal_im, num_im, zero_mul, add_zero,
    self_im, shear_real, hi, mul_zero, num_re, sub_zero, zero_add] at hm
  exact ⟨by linarith only [hr,hu,hl,mul_nonneg (sq_nonneg a) (sq_nonneg ‖u‖)],
    by linarith only [hm]⟩

variable (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
  ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
include ibp

lemma lap_real (x : domain n) :
    (⟪toVel (lap x),toVel (vel x)⟫_ℂ).im = 0 := by
  have h (j : Fin 3) : (⟪lap x j,vel x j⟫_ℂ).im = 0 := by
    have hj : jet DiscD (vel x j) (du x 0 j) (du x 1 j) (lap x j) :=
      ⟨x.property.2.1 0 j, x.property.2.1 1 j,
        ddu x 0 0 j, ddu x 0 1 j, ddu x 1 0 j, ddu x 1 1 j,
        x.property.2.2.1 0 0 j, x.property.2.2.1 0 1 j,
        x.property.2.2.1 1 0 j, x.property.2.2.1 1 1 j,rfl⟩
    rw [lap_pair ibp hj hj.1 hj.2.1, neg_im, add_im]
    change -(RCLike.im (⟪du x 0 j,du x 0 j⟫_ℂ) + RCLike.im (⟪du x 1 j,du x 1 j⟫_ℂ)) = 0
    rw [inner_self_im, inner_self_im, add_zero, neg_zero]
  rw [PiLp.inner_apply, Fin.sum_univ_three, add_im, add_im]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 2)).trans (by simp)

lemma invertible (hn : n ≠ 0) (hl : IsCompactOperator (low n))
    (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (a : ℝ) : IsUnit (1 - lift S (lower n a) (lower_mem a)) := by
  by_contra h
  obtain ⟨x,hx,he⟩ := (compact_fixed_iff (lift_compact S _ (lower_mem a) hl)).mpr h
  obtain ⟨hb,hd⟩ := (solve_iff S hS a x 0).mp (by
    rw [map_zero, map_zero, ContinuousLinearMap.sub_apply, he]; exact sub_self _)
  have hu := (shift_coercive hb (lap_pair_nonpos ibp x) (lap_real ibp x)
    (press_pair ibp x hd)).1
  rw [Submodule.coe_zero, inner_zero_right, zero_re] at hu
  have hz : toVel (vel x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _)))
  have hv := (map_eq_zero_iff toVel toVel.injective).mp hz
  refine fix_ne S hS 0 a 0 (.inl hn) x hx ?_ hv
  have hpr := (hS ⟨_, lower_mem a x⟩ x).mp he
  rw [hpr, zero_smul, add_zero]
  change constantTerm n 0 a (low n x) + embed (drive (toVel (vel x))) = _
  rw [hz, map_zero, map_zero, add_zero]

end Pipeflow.EnergyProof
