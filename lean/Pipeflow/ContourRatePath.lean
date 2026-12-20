/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRates

/-! # One-sided derivatives of the contour and the saturated weight -/
noncomputable section
namespace Pipeflow.Contour
open Set Filter
open scoped Topology

theorem hasPath₁ {n : ℕ} {l t : ℝ} {b : Bool} (ht : t ≤ join n l)
    (h : b = true → t < join n l) :
    HasDerivWithinAt (path n l) (speed₁ n l) (side b t) t := by
  have hd : HasDerivAt (fun r : ℝ => (r : ℂ) * speed₁ n l) (speed₁ n l) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.mul_const (speed₁ n l)
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (path_first ht)
  cases b
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact path_first (le_trans (show r ≤ t from hr) ht)
  · filter_upwards [(eventually_le_nhds (h rfl)).filter_mono nhdsWithin_le_nhds] with r hr
    exact path_first hr

theorem hasPath₂ {n : ℕ} {l t : ℝ} {b : Bool} (ht : join n l ≤ t)
    (h : b = false → join n l < t) :
    HasDerivWithinAt (path n l) speed₂ (side b t) t := by
  have hd : HasDerivAt (fun r : ℝ => 1 - (1 - (r : ℂ)) * speed₂) speed₂ t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.const_sub 1).mul_const speed₂).const_sub 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (path_second ht)
  cases b
  · filter_upwards [(eventually_ge_nhds (h rfl)).filter_mono nhdsWithin_le_nhds] with r hr
    exact path_second hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact path_second (le_trans ht (show t ≤ r from hr))

theorem hasWeight (n : ℕ) (l t : ℝ) (b : Bool) :
    HasDerivWithinAt (weight n l) (weightRate n l t b) (side b t) t := by
  have hd : HasDerivAt (mSq n l) (l^2) t := by
    exact (((hasDerivAt_id' t).const_mul (l^2)).const_add ((n : ℝ)^2)).congr_deriv (mul_one _)
  have hm : Monotone (mSq n l) :=
    fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (sq_nonneg l)) _
  have hc : Tendsto (mSq n l) (𝓝[side b t] t) (𝓝 (mSq n l t)) :=
    hd.continuousAt.continuousWithinAt
  have ht : t ∈ side b t := by cases b <;> simp [side]
  unfold weightRate
  split
  · rename_i h
    have he : ∀ᶠ r in 𝓝[side b t] t, mSq n l r ≤ 49 := by
      rcases h with h | ⟨h, rfl⟩
      · exact hc.eventually_le_const h
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hm (show r ≤ t from hr)).trans_eq h
    refine (hd.div_const 49).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [he] with r hr
    exact min_eq_right ((div_le_one (by norm_num : (0 : ℝ) < 49)).mpr hr)
  · rename_i h
    have he : ∀ᶠ r in 𝓝[side b t] t, 49 ≤ mSq n l r := by
      rcases (le_of_not_gt (fun hl => h (.inl hl))).eq_or_lt with he | hg
      · have hb : b = true := by
          cases b
          · exact (h (.inr ⟨he.symm, rfl⟩)).elim
          · rfl
        subst b
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact he.trans_le (hm (show t ≤ r from hr))
      · exact hc.eventually_const_le hg
    refine (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [he] with r hr
    exact min_eq_left ((one_le_div (by norm_num : (0 : ℝ) < 49)).mpr hr)

theorem hasSolution {n : ℕ} {l t : ℝ} {s : Set ℝ} {q : ℂ → SixState} {v : SixState} {dx : ℂ}
    (hq : HasDerivAt q v (path n l t)) (hx : HasDerivWithinAt (path n l) dx s t) :
    HasDerivWithinAt (fun r => q (path n l r)) (dx • v) s t :=
  hq.scomp_hasDerivWithinAt t hx

end Pipeflow.Contour
