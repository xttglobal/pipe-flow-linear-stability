/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroMonotone
import Pipeflow.ZeroScales
import Pipeflow.ZeroSplit

/-! # Budget for the part of the radial integral before the last interval -/
namespace Pipeflow
open Set intervalIntegral
open MeasureTheory (volume)

/-- On a long separated last piece the integral itself controls
the value at its left endpoint. This replaces the iteration of the
pointwise drop by a single monotonicity estimate. -/
private theorem absorbEarlier {f : ℝ → ℝ} {x e y : ℝ} (hx : 0 ≤ x)
    (hxe : x ≤ e) (he : e ≤ 1) (hf : ContinuousOn f (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1))
    (hpre : (∫ t in (0:ℝ)..x, f t) ≤ 5*(e-x)*f x)
    (hlast : (∫ t in x..e, f t) ≤ y*f e) :
    (∫ t in (0:ℝ)..e, f t) ≤ 6*y*f e := by
  have h₁ := (hf.mono (Icc_subset_Icc le_rfl (hxe.trans he))).intervalIntegrable_of_Icc (μ := volume) hx
  have h₂ := (hf.mono (Icc_subset_Icc hx he)).intervalIntegrable_of_Icc (μ := volume) hxe
  have hlower : (e-x)*f x ≤ ∫ t in x..e, f t := by
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_on hxe intervalIntegrable_const h₂ fun t ht =>
      hm ⟨hx, hxe.trans he⟩ ⟨hx.trans ht.1, ht.2.trans he⟩ ht.1
  rw [← integral_add_adjacent_intervals h₁ h₂]
  linarith only [hlower, hpre, hlast]

theorem zeroInterior {L κ c y : ℝ} {Ω p : ℝ → ℂ} (h : ZeroRadial L κ c Ω p)
    (hL : 0 ≤ L) (hk : 0 < κ) (hy : 0 < y) (hcap : y ≤ 5/8)
    (hcut : y = 5/8 ∨ endLambda κ c y = 56) :
    (∫ t in (0:ℝ)..(1-y), ‖Ω t‖) ≤ endAllowance y*y*‖Ω (1-y)‖ := by
  have he : 1-y ∈ Icc (0:ℝ) 1 := ⟨by linarith, sub_le_self _ hy.le⟩
  have hm := (zeroMonotone hL h).1
  unfold endAllowance
  split
  · rename_i hye
    have hi := (h.1.norm.mono (Icc_subset_Icc le_rfl he.2)).intervalIntegrable_of_Icc (μ := volume) he.1
    have heq : 3/5*y = 1-y-0 := by rw [hye]; norm_num
    rw [heq, ← smul_eq_mul, ← integral_const]
    exact integral_mono_on he.1 hi intervalIntegrable_const fun t ht =>
      hm ⟨ht.1, ht.2.trans he.2⟩ he ht.2
  rename_i hye
  obtain ⟨hs, hb⟩ := zeroScales hk hy (hcut.resolve_left hye)
  rcases le_total |c| (4*y) with hc | hc
  · exact (splitIntegral h hL hk hy he).trans
      (mul_le_mul_of_nonneg_right (hs hc) (norm_nonneg _))
  obtain ⟨hs₁, hs₂⟩ := hb hc
  let x := max 0 (1-|c|/2)
  have hx : 0 ≤ x := le_max_left _ _
  have hxe : x ≤ 1-y := max_le he.1 (by linarith only [hc, hy])
  have hsep : (∀ t ∈ Icc x (1-y), |c|/2 ≤ 1-t-c) ∨
      (∀ t ∈ Icc x (1-y), 1-t-c ≤ -(|c|/2)) := by
    rcases le_total c 0 with hc0 | hc0
    · left
      intro t ht
      rw [abs_of_nonpos hc0]
      linarith only [ht.2, hy, hc0]
    · right
      intro t ht
      have hxt := (le_max_right (0:ℝ) (1-|c|/2)).trans ht.1
      rw [abs_of_nonneg hc0] at hxt ⊢
      linarith only [hxt]
  have hlast := (separatedIntegral h hL hk (by linarith only [hc, hy] : 0 < |c|/2)
    hx hxe he.2 hsep).trans (mul_le_mul_of_nonneg_right hs₁ (norm_nonneg _))
  apply absorbEarlier hx hxe he.2 h.1.norm hm _ hlast
  rcases le_total (1-|c|/2) 0 with hx0 | hx0
  · have hx' : x = 0 := max_eq_left hx0
    rw [hx', integral_same]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he.1)) (norm_nonneg _)
  · have hx' : x = 1-|c|/2 := max_eq_right hx0
    refine (splitIntegral h hL hk hy ⟨hx, hxe.trans he.2⟩).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hx']
    linarith only [hs₂]

end Pipeflow
