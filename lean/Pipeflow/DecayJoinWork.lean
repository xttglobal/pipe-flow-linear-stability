/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinModes
import Pipeflow.ModalExistForce
import Pipeflow.ModalGraphDomain

/-! # Work of the base flow and wall shear in a forced mode -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal
open scoped ComplexConjugate

lemma size_sq (u : DiscVector) :
    discSize u ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 := by
  rw [discSize, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

lemma coord_symm (i : Fin 2) (v w : DiscScalar) :
    inner ℂ v (coord i w) = inner ℂ (coord i v) w := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coord_ae i v, coord_ae i w] with x hv hw
  simp only [hv, hw, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

lemma base_inner (v : DiscScalar) : inner ℂ v (base v) =
    (↑(‖v‖^2 - ‖coord 0 v‖^2 - ‖coord 1 v‖^2) : ℂ) := by
  change inner ℂ v (v - coord 0 (coord 0 v) - coord 1 (coord 1 v)) = _
  rw [inner_sub_right, inner_sub_right, coord_symm 0 v, coord_symm 1 v,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp

lemma coord_sq (v : DiscScalar) : ‖coord 0 v‖^2 + ‖coord 1 v‖^2 ≤ ‖v‖^2 := by
  have hn : 0 ≤ (inner ℂ v (base v)).re := by
    change 0 ≤ RCLike.re (inner ℂ v (base v))
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v (base v))]
    apply integral_nonneg_of_ae
    filter_upwards [base_ae v, Graph.inDisc] with x hv hx
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    change 0 ≤ (inner ℂ (v x) (base v x)).re
    rw [hv, RCLike.inner_apply, mul_assoc, mul_conj]
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_sub, ← ofReal_mul, ofReal_re]
    exact mul_nonneg (by linarith) (normSq_nonneg _)
  rw [base_inner, ofReal_re] at hn
  linarith

def work (u : DiscVector) : ℂ := 2 * inner ℂ (u 2) (shear (WithLp.toLp 2 u))

lemma work_le (u : DiscVector) : ‖work u‖ ≤ discSize u^2 := by
  change ‖2 * inner ℂ (u 2) (coord 0 (u 0) + coord 1 (u 1))‖ ≤ _
  rw [inner_add_right, coord_symm, coord_symm, norm_mul, Complex.norm_ofNat, size_sq]
  have hb := (norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm (𝕜 := ℂ) (coord 0 (u 2)) (u 0))
      (norm_inner_le_norm (𝕜 := ℂ) (coord 1 (u 2)) (u 1)))
  linarith only [hb, coord_sq (u 2), sq_nonneg (‖coord 0 (u 2)‖ - ‖u 0‖),
    sq_nonneg (‖coord 1 (u 2)‖ - ‖u 1‖)]

def speed (u : DiscVector) : ℝ :=
  ∑ j, (‖u j‖^2 - ‖coord 0 (u j)‖^2 - ‖coord 1 (u j)‖^2)

lemma speed_le (u : DiscVector) : |speed u| ≤ discSize u^2 := by
  rw [speed, discSize, PiLp.norm_sq_eq_of_L2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  change |‖u j‖^2 - ‖coord 0 (u j)‖^2 - ‖coord 1 (u j)‖^2| ≤ ‖u j‖^2
  exact abs_le.mpr ⟨by linarith only [coord_sq (u j), sq_nonneg ‖u j‖],
    by linarith only [sq_nonneg ‖coord 0 (u j)‖, sq_nonneg ‖coord 1 (u j)‖]⟩

def load (u f : DiscVector) : ℂ := ∑ j, inner ℂ (u j) (f j)

lemma load_le (u f : DiscVector) : ‖load u f‖ ≤ discSize u * discSize f := by
  simpa only [load, discSize, PiLp.inner_apply] using norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 u : Vel) (WithLp.toLp 2 f : Vel)

end Pipeflow.DecayWork
