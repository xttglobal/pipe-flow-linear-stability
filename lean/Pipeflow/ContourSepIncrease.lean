/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRight

/-! # Increase with different one-sided derivatives at a break -/
namespace Pipeflow
open Set Filter
open scoped Topology

/-- Positive left derivatives exclude a minimum anywhere except the left end.
Right derivatives give the other half of continuity at interior break points. -/
theorem contourIncrease {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (ha : ContinuousWithinAt g (Ici a) a)
    (hl : ∀ t ∈ Ioc a b, ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt g d (Iic t) t)
    (hr : ∀ t ∈ Ioo a b, ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt g d (Ici t) t) :
    g a < g b := by
  have hcont : ContinuousOn g (Icc a b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hat
    · exact ha.mono Icc_subset_Ici_self
    obtain ⟨_, _, hleft⟩ := hl t ⟨hat, ht.2⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · exact hleft.continuousWithinAt.mono Icc_subset_Iic_self
    obtain ⟨_, _, hright⟩ := hr t ⟨hat, htb⟩
    exact (continuousAt_iff_continuous_left_right.mpr
      ⟨hleft.continuousWithinAt, hright.continuousWithinAt⟩).continuousWithinAt
  have hmin : ∀ t ∈ Ioc a b, ¬ IsMinOn g (Icc a b) t := by
    intro t ht hm
    obtain ⟨d, hd, hder⟩ := hl t ht
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t from lt_irrefl t)).mp
      (hder.mono Iio_subset_Iic_self)
    obtain ⟨u, hu, hsu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).and
      (hs.eventually_const_lt hd)).exists
    rw [slope_comm] at hsu
    exact ((slope_pos_iff_of_le hu.2.le).mp hsu).not_ge
      (isMinOn_iff.mp hm u ⟨hu.1.le, hu.2.le.trans ht.2⟩)
  obtain ⟨t, ht, htm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont
  have hat : a = t := ht.1.eq_or_lt.resolve_right fun h => hmin t ⟨h, ht.2⟩ htm
  subst t
  exact lt_of_not_ge fun h => hmin b ⟨hab, le_rfl⟩
    (isMinOn_iff.mpr fun x hx => h.trans (isMinOn_iff.mp htm x hx))

end Pipeflow
