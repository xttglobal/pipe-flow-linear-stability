/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.Compact

namespace Pipeflow

/-- Combine the bounds at small and large frequencies with strict negativity
on the compact set of remaining spectral points. -/
theorem uniformGap {E : ℝ → ℤ → ℂ → Prop} {δ ε A B : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hneg : ∀ a n s, E a n s → s.re < 0)
    (hsmall : ∀ a n s, E a n s → n = 0 → |a| ≤ δ → s.re ≤ -ε)
    (hlarge : ∀ a n s, E a n s → A ≤ |a| ∨ N ≤ n.natAbs → s.re ≤ -1)
    (hbound : ∀ a n s, E a n s → |a| ≤ A → -1 ≤ s.re → ‖s‖ ≤ B)
    (hclosed : ∀ n, IsClosed {q : ℝ × ℂ | (n ≠ 0 ∨ δ ≤ |q.1|) ∧ E q.1 n q.2}) :
    ∃ b : ℝ, b < 0 ∧ ∀ a n s, E a n s → s.re ≤ b := by
  -- Once closedness is assumed, the sign of the cutoff is immaterial.
  clear hδ
  let modes := Set.Icc (-(N : ℤ)) (N : ℤ)
  let F := ⋃ n ∈ modes, {q : ℝ × ℂ | (n ≠ 0 ∨ δ ≤ |q.1|) ∧ E q.1 n q.2}
  have hF : IsClosed F :=
    (Set.finite_Icc _ _).isClosed_biUnion fun n _ => hclosed n
  let K := (Set.Icc (-A) A ×ˢ Metric.closedBall (0 : ℂ) B) ∩ F
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right hF
  -- Adjoining both bounds also covers an empty middle region.
  let R := (fun q : ℝ × ℂ => q.2.re) '' K
  have hR : IsCompact R := hK.image (Complex.continuous_re.comp continuous_snd)
  obtain ⟨b, hb, hmax⟩ :=
    ((hR.insert (-1)).insert (-ε)).exists_isGreatest (Set.insert_nonempty _ _)
  refine ⟨b, ?_, ?_⟩
  · rcases hb with (rfl | rfl | ⟨q, hq, rfl⟩)
    · exact neg_lt_zero.mpr hε
    · exact neg_lt_zero.mpr one_pos
    · obtain ⟨n, _, _, he⟩ := Set.mem_iUnion₂.mp hq.2
      exact hneg _ n _ he
  · intro a n s he
    have h1 : (-1 : ℝ) ≤ b := hmax (Or.inr (Or.inl rfl))
    by_cases ha : n = 0 ∧ |a| ≤ δ
    · exact (hsmall a n s he ha.1 ha.2).trans (hmax (Or.inl rfl))
    by_cases hlarge' : A ≤ |a| ∨ N ≤ n.natAbs
    · exact (hlarge a n s he hlarge').trans h1
    rcases le_total s.re (-1) with hs | hs
    · exact hs.trans h1
    have haA := le_of_not_ge (fun h => hlarge' (Or.inl h))
    have hn : n ∈ modes := by
      have hlt : n.natAbs < N := lt_of_not_ge (fun h => hlarge' (Or.inr h))
      change -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)
      omega
    have hball : s ∈ Metric.closedBall (0 : ℂ) B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound a n s he haA hs
    have hcut : n ≠ 0 ∨ δ ≤ |a| := or_iff_not_imp_left.mpr fun h =>
      le_of_not_ge fun h' => ha ⟨not_not.mp h, h'⟩
    have hmem : (a, s) ∈ F := Set.mem_iUnion₂.mpr ⟨n, hn, hcut, he⟩
    exact hmax (Or.inr (Or.inr ⟨(a, s), ⟨⟨abs_le.mp haA, hball⟩, hmem⟩, rfl⟩))

end Pipeflow
