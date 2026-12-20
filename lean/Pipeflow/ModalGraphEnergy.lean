/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphLift
import Pipeflow.ModalExistGreen

/-! # A regular point of the spectral pencil -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Complex Modal
open scoped InnerProductSpace

variable {n : ℤ}

def lap (x : Jet) : DiscVector := ddu x 0 0 + ddu x 1 1

def press (a : ℝ) (x : Jet) : DiscVector := planar (dp x) + (I * a) • Graph.axial (prs x)

lemma balance_force {R a b : ℝ} {x : Jet} (h : momentum R a b x) :
    force R a (toVel (vel x)) = ((↑(b * R + a^2) : ℂ)) • toVel (vel x) -
      toVel (lap x) + toVel (press a x) := by
  change toVel (forcing R a (vel x)) = _
  rw [← map_smul, ← map_sub, ← map_add]
  apply congrArg toVel
  unfold press lap
  push_cast
  unfold momentum at h
  rw [show forcing R a (vel x) =
      (planar (dp x) - (ddu x 0 0 + ddu x 1 1)) - (b : ℂ) • (-(R : ℂ)) • vel x -
      (-(I * a)) • Graph.axial (prs x) - (-(a : ℂ)^2) • vel x by
    rw [h]
    abel]
  module

lemma real_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v

lemma eigen_bound {R a b : ℝ} {u l p : Vel}
    (he : force R a u = (b : ℂ) • u - l + p)
    (hl : (⟪l,u⟫_ℂ).re ≤ 0) (hp : ⟪p,u⟫_ℂ = 0) (hu : u ≠ 0) : b ≤ ‖force R a‖ := by
  have h : (⟪force R a u,u⟫_ℂ).re ≤ ‖force R a‖ * ‖u‖ ^ 2 := by
    have h₁ : (⟪force R a u,u⟫_ℂ).re ≤ ‖force R a u‖ * ‖u‖ := re_inner_le_norm (𝕜 := ℂ) (force R a u) u
    rw [sq, ← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right ((force R a).le_opNorm u) (norm_nonneg _))
  rw [he,inner_add_left,hp,add_zero,inner_sub_left,inner_smul_left,
    conj_ofReal,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,real_self] at h
  exact le_of_mul_le_mul_right ((le_sub_iff_add_le.mpr (add_le_of_nonpos_right hl)).trans h) (sq_pos_of_pos (norm_pos_iff.mpr hu))

section
variable (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
  ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
include ibp

lemma press_pair {a : ℝ} (x : domain n) (hd : du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2) :
    ⟪toVel (press a x),toVel (vel x)⟫_ℂ = 0 := by
  have he : du x 0 0 + du x 1 1 + (I * a) • vel x 2 = 0 := by
    rw [hd, neg_smul, neg_add_cancel]
  have hp := pressure_pair ibp (u := toVel (vel x)) (a := a)
    (x.property.2.2.2 0) (x.property.2.2.2 1) (x.property.2.1 0 0) (x.property.2.1 1 1) he
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change ⟪dp x 0 + (I * a) • (0 : DiscScalar),vel x 0⟫_ℂ +
    ⟪dp x 1 + (I * a) • (0 : DiscScalar),vel x 1⟫_ℂ +
    ⟪(0 : DiscScalar) + (I * a) • prs x,vel x 2⟫_ℂ = 0
  rw [smul_zero, add_zero, add_zero, zero_add]
  exact hp

lemma lap_pair_nonpos (x : domain n) :
    (⟪toVel (lap x),toVel (vel x)⟫_ℂ).re ≤ 0 := by
  have h (j : Fin 3) : (⟪lap x j,vel x j⟫_ℂ).re ≤ 0 := by
    have hj : jet DiscD (vel x j) (du x 0 j) (du x 1 j) (lap x j) :=
      ⟨x.property.2.1 0 j, x.property.2.1 1 j,
        ddu x 0 0 j, ddu x 0 1 j, ddu x 1 0 j, ddu x 1 1 j,
        x.property.2.2.1 0 0 j, x.property.2.2.1 0 1 j,
        x.property.2.2.1 1 0 j, x.property.2.2.1 1 1 j,rfl⟩
    rw [lap_pair ibp hj hj.1 hj.2.1, neg_re, add_re, real_self, real_self]
    exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [PiLp.inner_apply, Fin.sum_univ_three, add_re, add_re]
  exact add_nonpos (add_nonpos (h 0) (h 1)) (h 2)

lemma regular_value (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℤ) : ∃ w, ¬ Eigen R a n w := by
  let b := (‖force R a‖ + 1) / R
  refine ⟨(b : ℂ), fun he => ?_⟩
  obtain ⟨x, hx, h⟩ := (eigen_iff R a (b : ℂ)).mp he
  have h' := (principal_iff _ _ _ _).mp ((scaled_equations R a hR _ x).mpr h)
  have hn : toVel (vel (scale R x)) ≠ 0 := (map_ne_zero_iff toVel toVel.injective).mpr hx
  have hb := eigen_bound (balance_force h'.1) (lap_pair_nonpos ibp (scale R x))
    (press_pair ibp (scale R x) h'.2) hn
  unfold b at hb
  rw [div_mul_cancel₀ _ hR.ne'] at hb
  linarith only [hb, sq_nonneg a]

end
end Pipeflow.Graph

