/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The two spectral extrema

The real part of an eigenvalue has a maximum in each nonempty closed
fibre with the numerical range bounds. There is no appeal to compactness
of the whole spectrum. The second extremum only needs an upper bound.
-/
namespace Pipeflow
open Set

theorem modalMaximum {R α : ℝ} {n : ℤ}
    (hne : ∃ s, Eigen R α n s)
    (hcl : IsClosed {s | Eigen R α n s})
    (hnum : ∀ s, Eigen R α n s → s.re ≤ 1 ∧ |s.im| ≤ |α| + 1) :
    IsGreatest (modalParts R α n) (m R α n) := by
  obtain ⟨z, hz⟩ := hne
  let K := Metric.closedBall (0 : ℂ) (|z.re| + |α| + 2) ∩ {s | Eigen R α n s}
  have hmem : ∀ s, Eigen R α n s → z.re ≤ s.re → s ∈ K := by
    intro s hs hzs
    obtain ⟨hr, hi⟩ := hnum s hs
    refine ⟨?_, hs⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have : |s.re| ≤ |z.re| + 1 := abs_le.mpr
      ⟨by linarith [neg_le_abs z.re], by linarith [abs_nonneg z.re]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hcl
  have hzK := hmem z hz le_rfl
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ Complex.continuous_re.continuousOn
  have hwmax : IsGreatest (modalParts R α n) w.re := by
    refine ⟨⟨w, hw.2, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total z.re s.re with h | h
    · exact hmax (hmem s hs h)
    · exact h.trans (hmax hzK)
  unfold m
  rw [hwmax.csSup_eq]
  exact hwmax

theorem globalEdge {R b : ℝ} (hb : b < 0)
    (hmax : ∀ α n, IsGreatest (modalParts R α n) (m R α n))
    (hgap : ∀ α n s, Eigen R α n s → s.re ≤ b) :
    IsLUB (fibreBounds R) (M R) ∧ M R < 0 := by
  have hupper : b ∈ upperBounds (fibreBounds R) := by
    rintro _ ⟨α, n, rfl⟩
    obtain ⟨s, hs, heq⟩ := (hmax α n).1
    exact heq ▸ hgap α n s hs
  have hne : (fibreBounds R).Nonempty := ⟨m R 0 0, 0, 0, rfl⟩
  have hlub : IsLUB (fibreBounds R) (M R) := isLUB_csSup hne ⟨b, hupper⟩
  exact ⟨hlub, lt_of_le_of_lt (hlub.2 hupper) hb⟩

theorem re_le_edge {R α : ℝ} {n : ℤ} {s : ℂ}
    (hmax : ∀ a j, IsGreatest (modalParts R a j) (m R a j))
    (hlub : IsLUB (fibreBounds R) (M R)) (hs : Eigen R α n s) : s.re ≤ M R :=
  ((hmax α n).2 ⟨s, hs, rfl⟩).trans (hlub.1 ⟨α, n, rfl⟩)

end Pipeflow
