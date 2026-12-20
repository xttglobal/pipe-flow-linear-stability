/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

namespace Pipeflow

open Filter

/-- For a closed spectral graph with bounded right half-plane part, the first
parameter admitting a nonnegative real part must admit a neutral value. -/
theorem firstNeutral {E : ℝ → ℂ → Prop} {R B : ℝ}
    (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hbase : ∀ s, E 1 s → s.re < 0)
    (hbound : ∀ r ∈ Set.Icc 1 R, ∀ s, E r s → 0 ≤ s.re → ‖s‖ ≤ B)
    (hclosed : IsClosed {q : ℝ × ℂ | q.1 ∈ Set.Icc 1 R ∧ E q.1 q.2})
    (hpersist : ∀ r ∈ Set.Ioc 1 R, ∀ s, E r s → 0 < s.re →
      ∀ᶠ t in nhds r, ∃ z : ℂ, E t z ∧ 0 < z.re)
    (hbad : ∃ s : ℂ, E R s ∧ 0 ≤ s.re) :
    ∃ r ∈ Set.Ioc 1 R, ∃ s : ℂ, E r s ∧ s.re = 0 := by
  let K := {q : ℝ × ℂ | q.1 ∈ Set.Icc 1 R ∧ E q.1 q.2} ∩
    {q : ℝ × ℂ | 0 ≤ q.2.re}
  have hK : IsCompact K := by
    have hI : IsCompact (Set.Icc 1 R) := isCompact_Icc
    refine (hI.prod (isCompact_closedBall (0 : ℂ) B)).of_isClosed_subset
      (hclosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd))) ?_
    rintro ⟨r, s⟩ ⟨⟨hr, hs⟩, hnonneg⟩
    refine ⟨hr, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact hbound r hr s hs hnonneg
  obtain ⟨z, hz, hze⟩ := hbad
  have hne : K.Nonempty := ⟨(R, z), ⟨⟨hR, le_rfl⟩, hz⟩, hze⟩
  obtain ⟨⟨r, s⟩, ⟨⟨hr, hs⟩, hnonneg⟩, hmin⟩ :=
    hK.exists_isMinOn hne continuous_fst.continuousOn
  have hleft : 1 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    rintro rfl
    exact (hbase s hs).not_ge hnonneg
  refine ⟨r, ⟨hleft, hr.2⟩, s, hs, le_antisymm (le_of_not_gt ?_) hnonneg⟩
  intro hpos
  -- Persistence gives another point of K strictly before its minimum.
  obtain ⟨a, ha, hnear⟩ :=
    exists_Ioc_subset_of_mem_nhds' (hpersist r ⟨hleft, hr.2⟩ s hs hpos) hleft
  obtain ⟨t, hat, htr⟩ := exists_between ha.2
  obtain ⟨w, hw, hwpos⟩ := hnear (show t ∈ Set.Ioc a r from ⟨hat, htr.le⟩)
  have ht : t ∈ Set.Icc 1 R := ⟨ha.1.trans hat.le, htr.le.trans hr.2⟩
  exact htr.not_ge (isMinOn_iff.mp hmin (t, w) ⟨⟨ht, hw⟩, hwpos.le⟩)

end Pipeflow
