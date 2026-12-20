/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SpectralReduction

namespace Pipeflow
open Set

/-- The high-frequency estimate leaves only finitely many modes and a bounded
axial interval. In mode zero the small-frequency estimate covers the part
where continuity is unavailable. -/
theorem uniformResolvent {R d : ℝ} {z : ℂ} {F : ℝ → ℤ → ℝ} (hR : 0 < R) (hd : 0 < d)
    (hhigh : ∀ a n, 2 - z.re ≤ dissipation a n / R → F a n ≤ 1)
    (hsmall : ∀ a : ℝ, |a| ≤ d / 2 → F a 0 ≤ 2 / d)
    (hcont : ∀ n, ContinuousOn (fun a => F a n) {a | n ≠ 0 ∨ (a : ℝ) ≠ 0}) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a n, F a n ≤ B := by
  let T := max 1 ((2 - z.re) * R / 2)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hcut : (2 - z.re) * R ≤ 2 * T :=
    (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (le_max_right _ _)
  let A := 2 * T + 2
  obtain ⟨N, hN⟩ := exists_nat_gt A
  let modes := Icc (-(N : ℤ)) (N : ℤ)
  let K := fun n : ℤ => Icc (-A) A ∩ ({a : ℝ | n ≠ 0} ∪ {a | d / 2 ≤ |a|})
  let values := ⋃ n ∈ modes, (fun a => F a n) '' K n
  have hvalues : IsCompact values := by
    refine (finite_Icc _ _).isCompact_biUnion fun n _ => ?_
    have hK : IsCompact (K n) := isCompact_Icc.inter_right
      (isClosed_const.union (isClosed_le continuous_const continuous_id.abs))
    refine hK.image_of_continuousOn ((hcont n).mono ?_)
    intro a ha
    exact ha.2.imp_right fun h => abs_pos.mp (lt_of_lt_of_le (half_pos hd) h)
  obtain ⟨B, hB⟩ := ((hvalues.insert (2 / d)).insert 1).bddAbove
  have h1 : 1 ≤ B := hB (Or.inl rfl)
  refine ⟨B, h1, ?_⟩
  intro a n
  by_cases hlarge : A ≤ |a| ∨ N ≤ n.natAbs
  · have hD := hcut.trans (largeDissipation hT hN.le hlarge)
    exact (hhigh a n ((le_div_iff₀ hR).mpr hD)).trans h1
  push Not at hlarge
  have hn : n ∈ modes := by
    change -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)
    omega
  by_cases hmid : n ≠ 0 ∨ d / 2 ≤ |a|
  · have ha : a ∈ K n := ⟨abs_le.mp hlarge.1.le, hmid⟩
    exact hB (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨n, hn, a, ha, rfl⟩)))
  push Not at hmid
  rw [hmid.1]
  exact (hsmall a hmid.2.le).trans (hB (Or.inr (Or.inl rfl)))

end Pipeflow
