/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Module

/-! # Uniqueness at a regular singular point with exponents 0 and −m

After projection onto a left eigenspace, multiplication by the corresponding
power removes the singularity. The mean value estimate has no loss in that power. -/
noncomputable section
namespace Pipeflow.Singular
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M L : E →L[ℝ] E} {e : ℝ → E →L[ℝ] E} {u : ℝ → E} {t : ℝ}

/-- The derivative bound is needed only away from the origin. -/
lemma segment {f d : ℝ → E} {C : ℝ} (ht : 0 < t) (h0 : ContinuousAt f 0) (hz : f 0 = 0)
    (hd : ∀ r ∈ Ioc 0 t, HasDerivAt f (d r) r ∧ ‖d r‖ ≤ C) : ‖f t‖ ≤ C*t := by
  have hlim : Tendsto (fun a => ‖f t - f a‖) (𝓝[>] (0:ℝ)) (𝓝 ‖f t‖) := by
    simpa [hz] using (tendsto_const_nhds (x := f t) |>.sub
      (h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).norm
  have klim : Tendsto (fun a => C * (t - a)) (𝓝[>] (0:ℝ)) (𝓝 (C*t)) := by
    simpa using (tendsto_const_nhds (x := C) |>.mul
      ((tendsto_const_nhds (x := t)).sub (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)))
  apply le_of_tendsto_of_tendsto hlim klim
  filter_upwards [Ioc_mem_nhdsGT ht] with a ha
  exact norm_image_sub_le_of_norm_deriv_le_segment' (f' := d) (b := t)
    (fun r hr => (hd r ⟨ha.1.trans_le hr.1, hr.2⟩).1.hasDerivWithinAt)
    (fun r hr => (hd r ⟨ha.1.trans_le hr.1, hr.2.le⟩).2) t ⟨ha.2, le_rfl⟩

lemma projected (j : ℕ) (hL : ∀ v, L (M v) = -(j:ℝ) • L v)
    {r : ℝ} {du : E} (hr : 0 < r) (hd : HasDerivAt u du r)
    (hu : r • du = M (u r) + r • e r (u r)) :
    HasDerivAt (fun x => x^j • L (u x)) (r^j • L (e r (u r))) r := by
  refine ((hasDerivAt_pow j r).smul (L.hasFDerivAt.comp_hasDerivAt r hd)).congr_deriv ?_
  have heq : r * ((j:ℝ)*r^(j-1)) = (j:ℝ)*r^j := by
    cases j with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ]; ring
  apply (smul_right_inj hr.ne').mp
  simp only [Function.comp_apply, smul_add, smul_smul, heq]
  rw [mul_comm r (r^j), ← smul_smul, ← L.map_smul, hu, map_add, map_smul, hL]
  module

lemma projection_bound (j : ℕ) (hL : ∀ v, L (M v) = -(j:ℝ) • L v)
    (ht : 0 < t) (h0 : ContinuousAt u 0) (hz : u 0 = 0)
    (hm : ∀ r ∈ Ioc 0 t, ‖u r‖ ≤ ‖u t‖)
    (hb : ∀ r ∈ Ioc 0 t, ‖L.comp (e r)‖ ≤ 1)
    (hd : ∀ r ∈ Ioc 0 t, ∃ du, HasDerivAt u du r ∧ r • du = M (u r) + r • e r (u r)) :
    ‖L (u t)‖ ≤ ‖u t‖ * t := by
  have h := segment (f := fun x => x^j • L (u x)) (d := fun x => x^j • L (e x (u x)))
    (C := t^j * ‖u t‖) ht ((continuousAt_id.pow j).smul (L.continuous.continuousAt.comp h0))
    (by simp [hz]) (by
      intro r hr
      obtain ⟨du, hdu, heq⟩ := hd r hr
      refine ⟨projected j hL hr.1 hdu heq, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.1.le j)]
      apply mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 j) _ (norm_nonneg _) (pow_nonneg ht.le j)
      exact ((L.comp (e r)).le_of_opNorm_le (hb r hr) _).trans (by rw [one_mul]; exact hm r hr))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le j), mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos ht j)

end Pipeflow.Singular
