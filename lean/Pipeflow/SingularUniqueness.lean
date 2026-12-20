/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SingularBalance
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace Pipeflow.Singular
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : E →L[ℝ] E} {e : ℝ → E →L[ℝ] E} {u : ℝ → E} {m : ℕ}

lemma small (L : E →L[ℝ] E) (he : ContinuousAt e 0) (h0 : e 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖L.comp (e r)‖ ≤ 1 := by
  have hc : ContinuousAt (fun x => ‖L.comp (e x)‖) 0 := (continuousAt_const.clm_comp he).norm
  exact ((hc.eventually (gt_mem_nhds (by simp [h0] : ‖L.comp (e 0)‖ < 1))).mono
    (fun _ h => le_of_lt h)).filter_mono nhdsWithin_le_nhds

/-- A solution with zero initial data cannot grow from the singular endpoint.
The two projections sum, up to sign, to a positive scalar multiple of the identity. -/
theorem unique (hm : 2 ≤ m) (hM : ∀ v, M (M v) = -(m:ℝ) • M v)
    (he : ContinuousAt e 0) (he0 : e 0 = 0) (hu : ContinuousAt u 0) (hz : u 0 = 0)
    (hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ du, HasDerivAt u du r ∧ r • du = M (u r) + r • e r (u r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), u r = 0 := by
  let P := M + (m:ℝ) • ContinuousLinearMap.id ℝ E
  have hP : ∀ v, P (M v) = -((0:ℕ):ℝ) • P v := by
    intro v
    simp [P, hM, neg_smul]
  obtain ⟨s, hs, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hd.and ((small M he he0).and (small P he he0)))
  filter_upwards [Ioc_mem_nhdsGT hs, (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1) :
    Iio (1:ℝ) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds] with r hr hr1
  have hc : ContinuousOn u (Icc 0 r) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x; exact hu.continuousWithinAt
    obtain ⟨_, hx', _⟩ := (hsub (show x ∈ Ioc 0 s from ⟨h, hx.2.trans hr.2⟩)).1
    exact hx'.continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.1.le) hc.norm
  have hrt := hmax (right_mem_Icc.mpr hr.1.le)
  change ‖u r‖ ≤ ‖u t‖ at hrt
  by_contra hne
  have hpos := (norm_pos_iff.mpr hne).trans_le hrt
  have ht0 : 0 < t := ht.1.lt_of_ne (by intro h; subst t; simp [hz] at hpos)
  have hmt : ∀ x ∈ Ioc 0 t, ‖u x‖ ≤ ‖u t‖ :=
    fun _ hx => hmax ⟨hx.1.le, hx.2.trans ht.2⟩
  have htt : Ioc 0 t ⊆ Ioc 0 s := Ioc_subset_Ioc_right (ht.2.trans hr.2)
  have bP := projection_bound 0 hP ht0 hu hz hmt (fun _ h => (hsub (htt h)).2.2)
    (fun _ h => (hsub (htt h)).1)
  have bM := projection_bound m hM ht0 hu hz hmt (fun _ h => (hsub (htt h)).2.1)
    (fun _ h => (hsub (htt h)).1)
  have hnorm := (norm_sub_le (P (u t)) (M (u t))).trans (add_le_add bP bM)
  rw [show P (u t) - M (u t) = (m:ℝ) • u t by simp [P], norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hnorm
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl := mul_lt_mul_of_pos_left (ht.2.trans_lt (show r < 1 from hr1)) hpos
  linarith only [hnorm, hl, mul_le_mul_of_nonneg_right hm' hpos.le]

end Pipeflow.Singular
