/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroVariance

namespace Pipeflow

open Set intervalIntegral
open MeasureTheory (volume)

/-- If a nonnegative increasing function at least doubles over every distance
`D`, the last segment of length `D` accounts for at least half its integral. -/
theorem halvingIntegral {f : ℝ → ℝ} {a b D : ℝ} (hD : 0 < D) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hdrop : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, D ≤ t-s → f s ≤ f t/2) :
    (∫ t in a..b, f t) ≤ 2*D*f b := by
  have hint {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable f volume x y :=
    (hf.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have htail (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ t in x..b, f t) ≤ (b - x) * f b := by
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_on hx.2 (hint hx.1 hx.2 le_rfl) intervalIntegrable_const
      fun t ht => hm ⟨hx.1.trans ht.1, ht.2⟩ ⟨hab, le_rfl⟩ ht.2
  rcases le_total (b - D) a with hshort | hlong
  · exact (htail a ⟨le_rfl, hab⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hnn b ⟨hab, le_rfl⟩))
  have hleft : b - D ≤ b := sub_le_self _ hD.le
  have hright : a ≤ a + D := le_add_of_nonneg_right hD.le
  have hmid : a + D ≤ b := le_sub_iff_add_le.mp hlong
  have hI := hint le_rfl hlong hleft
  have hJ := hint hright hmid le_rfl
  have hshift : IntervalIntegrable (fun t => f (t + D)) volume a (b - D) := by
    simpa only [add_sub_cancel_right] using hJ.comp_add_right D
  have hhalf := integral_mono_on hlong hI (hshift.div_const 2) fun t ht =>
    hdrop t ⟨ht.1, ht.2.trans hleft⟩ (t + D)
      ⟨ht.1.trans (le_add_of_nonneg_right hD.le), le_sub_iff_add_le.mp ht.2⟩
      (by rw [add_sub_cancel_left])
  rw [integral_div, integral_comp_add_right, sub_add_cancel] at hhalf
  have hpos : 0 ≤ ∫ t in a..(a + D), f t :=
    integral_nonneg hright fun t ht => hnn t ⟨ht.1, ht.2.trans hmid⟩
  linarith only [hhalf, hpos, htail (b - D) ⟨hlong, hleft⟩,
    integral_add_adjacent_intervals hI (hint hlong hleft le_rfl),
    integral_add_adjacent_intervals (hint le_rfl hright hmid) hJ]

#print axioms halvingIntegral

end Pipeflow
