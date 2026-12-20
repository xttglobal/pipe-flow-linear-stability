/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyShear
import Pipeflow.ModalGraphEnergy

/-! # Stability from a lower bound on the shifted energy form -/

namespace Pipeflow.EnergyProof
open Graph Modal Complex
open scoped InnerProductSpace

private lemma cost_balance {R a : ℝ} {s : ℂ} {x : Jet} (h : momentum R a s x) :
    force R a (toVel (vel x)) - (s * R) • toVel (vel x) =
      (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) := by
  change toVel (forcing R a (vel x)) - _ = _
  rw [← map_smul toVel, ← map_sub toVel, ← map_smul toVel, ← map_sub toVel, ← map_add toVel]
  apply congrArg toVel
  unfold press lap
  unfold momentum at h
  rw [show forcing R a (vel x) =
      (planar (dp x) - (ddu x 0 0 + ddu x 1 1)) - s • (-(R : ℂ)) • vel x -
      (-(I * a)) • Graph.axial (prs x) - (-(a : ℂ)^2) • vel x by
    rw [h]
    abel]
  module

private lemma cost_upper {R a : ℝ} {s : ℂ} {u l p : Vel} (hR : 0 < R) (h81 : R ≤ 81)
    (hs : 0 ≤ s.re) (hl : (⟪l,u⟫_ℂ).re ≤ 0) (hp : ⟪p,u⟫_ℂ = 0)
    (he : force R a u - (s * R) • u = (a : ℂ)^2 • u - l + p) :
    (⟪force R a u - (s * R) • u,u⟫_ℂ).re ≤ 81 * (⟪shearOp u,u⟫_ℂ).re := by
  have h₀ : 0 ≤ (⟪force R a u - (s * R) • u,u⟫_ℂ).re := by
    rw [he, inner_add_left, hp, add_zero, inner_sub_left, ← ofReal_pow, inner_smul_left,
      conj_ofReal, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, real_self]
    exact sub_nonneg.mpr (hl.trans (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h₁ : (⟪force R a u - (s * R) • u,u⟫_ℂ).re ≤ R * (⟪shearOp u,u⟫_ℂ).re := by
    have him : (⟪u,u⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) u
    rw [inner_sub_left, sub_re, flow_real, inner_smul_left, mul_re, conj_re, him,
      mul_zero, sub_zero, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, real_self]
    exact sub_le_self _ (mul_nonneg (mul_nonneg hs hR.le) (sq_nonneg _))
  have hshear := nonneg_of_mul_nonneg_right (h₀.trans h₁) hR
  exact h₁.trans (mul_le_mul_of_nonneg_right h81 hshear)

/-- A mode with nonnegative growth would give a force whose cost is at most
the shift times the squared velocity norm, contradicting the strict margin. -/
theorem cost_stable
    (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
      ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
    {n : ℤ} {a R T : ℝ} {s : ℂ} (hR : 0 < R) (h81 : R ≤ 81)
    (hcost : ∀ (x : domain n) (f : sector n),
      (81:ℂ) • shearOp (toVel (vel x)) - (↑(81*T):ℂ) • toVel (vel x) + (81:ℂ) • (f : Vel) =
        (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) →
      du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 →
      (T-(-1/2000)) * ‖toVel (vel x)‖^2 ≤ (⟪toVel (vel x),(f : Vel)⟫_ℂ).re)
    (he : Eigen R a n s) : s.re < 0 := by
  by_contra! hs
  obtain ⟨y,hy,heq⟩ := (eigen_iff R a s).mp he
  let x := scale R y
  let u := toVel (vel x)
  have hu : u ∈ sector n := in_sector x.property.1
  have hn : u ≠ 0 := (map_ne_zero_iff toVel toVel.injective).mpr hy
  obtain ⟨hm,hd⟩ := (principal_iff R a s x).mp ((scaled_equations R a hR s y).mpr heq)
  have hb := cost_balance hm
  have hupper := cost_upper hR h81 hs (lap_pair_nonpos ibp x) (press_pair ibp x hd) hb
  let w := force R a u - (s * R) • u
  let b := (81:ℂ) • shearOp u - (↑(81*T):ℂ) • u
  have hw : w ∈ sector n :=
    (sector n).sub_mem (force_sector R a n u hu) ((sector n).smul_mem _ hu)
  have hmem : b ∈ sector n :=
    (sector n).sub_mem ((sector n).smul_mem _ (shear_sector hu)) ((sector n).smul_mem _ hu)
  let f : sector n := ⟨(81:ℂ)⁻¹ • (w - b),
    (sector n).smul_mem _ ((sector n).sub_mem hw hmem)⟩
  have hf : b + (81:ℂ) • (f : Vel) = w := by
    change b + (81:ℂ) • (81:ℂ)⁻¹ • (w - b) = w
    rw [smul_inv_smul₀ (by norm_num : (81:ℂ) ≠ 0)]
    abel
  have hlow := hcost x f (hf.trans hb) hd
  change (T - (-1/2000)) * ‖u‖^2 ≤ (⟪u,(f : Vel)⟫_ℂ).re at hlow
  rw [← inner_conj_symm (𝕜 := ℂ) u (f : Vel), conj_re] at hlow
  change (⟪w,u⟫_ℂ).re ≤ 81 * (⟪shearOp u,u⟫_ℂ).re at hupper
  rw [← hf] at hupper
  simp only [b, inner_add_left, inner_sub_left, inner_smul_left, add_re, sub_re,
    mul_re, conj_re, conj_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, neg_zero,
    zero_mul, sub_zero, real_self] at hupper
  linarith only [hlow, hupper, sq_pos_of_pos (norm_pos_iff.mpr hn)]

end Pipeflow.EnergyProof
