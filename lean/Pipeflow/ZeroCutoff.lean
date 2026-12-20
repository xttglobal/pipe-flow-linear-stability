/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

namespace Pipeflow

/-- Choose the length of the last interval in the zero-mode argument. -/
theorem zeroCutoff {κ l c : ℝ} (hk : 0 < κ) (hl : 0 ≤ l) (hlk : l ^ 3 ≤ κ) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 5/8 ∧ l*y ≤ 15 ∧
      y * Real.sqrt (κ * (y + |c|)) ≤ 56 ∧
      (y = 5/8 ∨ y * Real.sqrt (κ * (y + |c|)) = 56) := by
  let F := fun y : ℝ => y * Real.sqrt (κ * (y + |c|))
  have hex : ∃ y : ℝ, 0 < y ∧ y ≤ 5/8 ∧ F y ≤ 56 ∧ (y = 5/8 ∨ F y = 56) := by
    rcases le_total (F (5/8)) 56 with h | h
    · exact ⟨5/8, by norm_num, le_rfl, h, Or.inl rfl⟩
    have hF : Continuous F := by unfold F; fun_prop
    have hmem : (56 : ℝ) ∈ Set.Icc (F 0) (F (5/8)) := ⟨by norm_num [F], h⟩
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5/8)
      hF.continuousOn hmem
    refine ⟨y, lt_of_le_of_ne hy.1 ?_, hy.2, he.le, Or.inr he⟩
    rintro rfl
    norm_num [F] at he
  obtain ⟨y, hy, hcap, hbound, he⟩ := hex
  refine ⟨y, hy, hcap, ?_, hbound, he⟩
  apply (pow_le_pow_iff_left₀ (mul_nonneg hl hy.le) (by norm_num : (0 : ℝ) ≤ 15)
    (by decide : (3 : ℕ) ≠ 0)).mp
  calc
    (l*y)^3 = y^2 * (l^3 * y) := by rw [mul_pow, pow_succ y 2, mul_left_comm]
    _ ≤ y^2 * (κ * (y + |c|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hlk (le_add_of_nonneg_right (abs_nonneg c)) hy.le hk.le) (sq_nonneg y)
    _ = (F y)^2 := by
      unfold F
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hk.le (add_nonneg hy.le (abs_nonneg c)))]
    _ ≤ 56^2 := pow_le_pow_left₀ (mul_nonneg hy.le (Real.sqrt_nonneg _)) hbound 2
    _ ≤ 15^3 := by norm_num

end Pipeflow
