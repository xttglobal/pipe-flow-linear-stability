/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphForces

/-! # The symmetric shear term in the modal energy identity -/

noncomputable section
namespace Pipeflow.EnergyProof
open Graph Modal MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

def shearOp : Vel →L[ℂ] Vel :=
  assemble ((coord 0).comp (atComp 2)) ((coord 1).comp (atComp 2)) shear

theorem shear_ae (u : Vel) (j : Fin 3) : ∀ᵐ x ∂discMeasure, shearOp u j x =
    ![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x, (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x] j := by
  fin_cases j
  · exact coord_ae 0 (u 2)
  · exact coord_ae 1 (u 2)
  · exact Modal.shear_ae u

theorem shear_sector {n : ℤ} {u : Vel} (hu : u ∈ sector n) : shearOp u ∈ sector n := by
  apply mem_sector.mpr
  intro t
  let f (i : Fin 2) := coord i (u 2)
  let p (i : Fin 2) := pull t (f i)
  have hp (i : Fin 2) : ∀ᵐ x ∂discMeasure,
      p i x = (rotate t x i : ℂ) * (chi n t * u 2 x) := by
    filter_upwards [pull_ae t (f i), (rotMP t).quasiMeasurePreserving.ae (coord_ae i (u 2)),
      vel_ae hu t] with x h k e
    exact h.trans (k.trans (congrArg ((rotate t x i : ℂ) * ·) e.2.2))
  have hk (i : Fin 2) : ∀ᵐ x ∂discMeasure,
      (chi n t • f i : DiscScalar) x = chi n t * ((x i : ℂ) * u 2 x) := by
    filter_upwards [Lp.coeFn_smul (chi n t) (f i), coord_ae i (u 2)] with x h k
    exact h.trans (congrArg (chi n t * ·) k)
  ext j : 1
  fin_cases j
  · change C t • p 0 + D t • p 1 = chi n t • f 0
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (C t • p 0) (D t • p 1), Lp.coeFn_smul (C t) (p 0),
      Lp.coeFn_smul (D t) (p 1), hp 0, hp 1, hk 0] with x h a b d e k
    rw [h, Pi.add_apply, a, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, d, e, k]
    simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_sub, ofReal_add, ofReal_mul]
    linear_combination (chi n t * (x 0 : ℂ) * u 2 x) * trig t
  · change C t • p 1 - D t • p 0 = chi n t • f 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (C t • p 1) (D t • p 0), Lp.coeFn_smul (C t) (p 1),
      Lp.coeFn_smul (D t) (p 0), hp 0, hp 1, hk 1] with x h a b d e k
    rw [h, Pi.sub_apply, a, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, d, e, k]
    simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_sub, ofReal_add, ofReal_mul]
    linear_combination (chi n t * (x 1 : ℂ) * u 2 x) * trig t
  · exact Modal.shear_sector hu t

private lemma coord_pair (i : Fin 2) (v w : DiscScalar) :
    ⟪coord i v, w⟫_ℂ = ⟪v, coord i w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coord_ae i v, coord_ae i w] with x hv hw
  rw [hv, hw, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

private lemma shear_inner (u : Vel) : ⟪shearOp u, u⟫_ℂ =
    conj ⟪shear u, u 2⟫_ℂ + ⟪shear u, u 2⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, inner_conj_symm]
  change ⟪coord 0 (u 2), u 0⟫_ℂ + ⟪coord 1 (u 2), u 1⟫_ℂ + ⟪shear u, u 2⟫_ℂ = _
  rw [coord_pair, coord_pair, shear_apply, inner_add_right]

theorem shear_real (u : Vel) : (⟪shearOp u, u⟫_ℂ).im = 0 := by
  rw [shear_inner, add_im, conj_im, neg_add_cancel]

private lemma base_real (v : DiscScalar) : (⟪base v, v⟫_ℂ).im = 0 := by
  change (⟪v - coord 0 (coord 0 v) - coord 1 (coord 1 v), v⟫_ℂ).im = 0
  rw [inner_sub_left, inner_sub_left, coord_pair 0, coord_pair 1]
  have h (w : DiscScalar) : (⟪w, w⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w
  rw [sub_im, sub_im, h, h, h, sub_zero, sub_zero]

theorem flow_real (R a : ℝ) (u : Vel) :
    (⟪force R a u, u⟫_ℂ).re = R * (⟪shearOp u, u⟫_ℂ).re := by
  rw [shear_inner, PiLp.inner_apply, Fin.sum_univ_three, force_zero, force_one, force_two,
    inner_add_left]
  simp only [inner_smul_left, add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    I_re, I_im, neg_re, neg_im, re_ofNat, im_ofNat, base_real]
  ring

end Pipeflow.EnergyProof
