/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroHalving
import Pipeflow.ZeroDrop
import Pipeflow.ZeroMonotone

namespace Pipeflow

open Set intervalIntegral
open MeasureTheory (volume)

/-- On either side of the critical point, separation gives a uniform
distance over which the modulus doubles. -/
theorem separatedIntegral {L κ c a b Q : ℝ} {Ω p : ℝ → ℂ} (h : ZeroRadial L κ c Ω p)
    (hL : 0 ≤ L) (hk : 0 < κ) (hQ : 0 < Q) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hsep : (∀ x ∈ Icc a b, Q ≤ 1-x-c) ∨ (∀ x ∈ Icc a b, 1-x-c ≤ -Q)) :
    (∫ t in a..b, ‖Ω t‖) ≤ 2*(13/Real.sqrt (κ*Q))*‖Ω b‖ := by
  obtain ⟨hm, hn, _⟩ := zeroMonotone hL h
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hD : 0 < 13 / Real.sqrt (κ*Q) := by positivity
  refine halvingIntegral hD hab (h.1.norm.mono hsub) (hm.mono hsub)
    (fun _ _ => norm_nonneg _) ?_
  intro s hs t ht hst
  have hst' : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  exact zeroDrop h hL hk hQ hm hn (hsub hs).1 (sub_pos.mp (hD.trans_le hst)) (hsub ht).2
    (hsep.imp (fun H x hx => H x (hst' hx)) (fun H x hx => H x (hst' hx))) hst

/-- Clip the critical interval to the integration domain. The middle piece
has length at most twice its radius, and both outer pieces are separated. -/
theorem splitIntegral {L κ c y b : ℝ} {Ω p : ℝ → ℂ} (h : ZeroRadial L κ c Ω p)
    (hL : 0 ≤ L) (hk : 0 < κ) (hy : 0 < y) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..b, ‖Ω t‖) ≤ (2*y + 4*(13/Real.sqrt (κ*y)))*‖Ω b‖ := by
  let a := min b (max 0 (1-c-y))
  let d := min b (max 0 (1-c+y))
  have ha : 0 ≤ a := le_min hb.1 (le_max_left _ _)
  have had : a ≤ d := min_le_min le_rfl (max_le_max le_rfl (by linarith only [hy]))
  have hdb : d ≤ b := min_le_left _ _
  have hab := had.trans hdb
  have hwidth : d - a ≤ 2*y := by
    rcases min_le_iff.mp (show min b (max 0 (1-c-y)) ≤ a from le_rfl) with hba | hmin
    · linarith only [hba, hdb, hy]
    have hlo := (le_max_right _ _).trans hmin
    apply sub_le_iff_le_add.mpr
    exact (min_le_right _ _).trans (max_le (by linarith only [ha, hy])
      (by linarith only [hlo]))
  have hm := (zeroMonotone hL h).1
  have hint {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      IntervalIntegrable (fun t => ‖Ω t‖) volume u v :=
    (h.1.norm.mono (Icc_subset_Icc hu (hv.trans hb.2))).intervalIntegrable_of_Icc huv
  have hmid := hint ha had hdb
  have hleft : (∫ t in (0:ℝ)..a, ‖Ω t‖) ≤ 2*(13/Real.sqrt (κ*y))*‖Ω b‖ := by
    rcases le_max_iff.mp (show a ≤ max 0 (1-c-y) from min_le_right _ _) with hzero | hsep
    · rw [ha.antisymm hzero, integral_same]
      positivity
    have ha1 := hab.trans hb.2
    apply (separatedIntegral h hL hk hy le_rfl ha ha1
      (Or.inl (fun x hx => by linarith only [hsep, hx.2]))).trans
    exact mul_le_mul_of_nonneg_left (hm ⟨ha, ha1⟩ hb hab) (by positivity)
  have hright : (∫ t in d..b, ‖Ω t‖) ≤ 2*(13/Real.sqrt (κ*y))*‖Ω b‖ := by
    rcases min_le_iff.mp (show min b (max 0 (1-c+y)) ≤ d from le_rfl) with hbd | hmin
    · rw [hdb.antisymm hbd, integral_same]
      positivity
    have hsep := (le_max_right _ _).trans hmin
    exact separatedIntegral h hL hk hy (ha.trans had) hdb hb.2
      (Or.inr (fun x hx => by linarith only [hsep, hx.1]))
  have hmiddle : (∫ t in a..d, ‖Ω t‖) ≤ 2*y*‖Ω b‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hwidth (norm_nonneg _))
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_on had hmid intervalIntegrable_const fun t ht =>
      hm ⟨ha.trans ht.1, ht.2.trans (hdb.trans hb.2)⟩ hb (ht.2.trans hdb)
  rw [← integral_add_adjacent_intervals (hint le_rfl (ha.trans had) hdb)
      (hint (ha.trans had) hdb le_rfl),
    ← integral_add_adjacent_intervals (hint le_rfl ha hab) hmid]
  linarith only [hleft, hmiddle, hright]

#print axioms separatedIntegral
#print axioms splitIntegral

end Pipeflow
