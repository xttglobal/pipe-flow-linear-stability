/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourSepJoin
import Mathlib.Topology.Order.IntermediateValue

/-! # Entering the derivative region and choosing the wall match -/
noncomputable section
namespace Pipeflow.Contour
open Set

/-- In units with common threshold 784, the three cutoffs are m₀² = 49,
√κ t = 28 and |κ (1-c) t| = 784. -/
def level (n : ℕ) (l κ c t : ℝ) : ℝ :=
  max (16*mSq n l t) (max (28*(Real.sqrt κ*t)) (|κ*(1-c)| * t))

theorem level_mono (n : ℕ) (l κ c : ℝ) : Monotone (level n l κ c) := by
  intro a b hab
  exact max_le_max (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hab (sq_nonneg l)) _) (by norm_num))
    (max_le_max (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)) (by norm_num))
      (mul_le_mul_of_nonneg_left hab (abs_nonneg _)))

theorem level_active {n : ℕ} {l κ c t : ℝ} (ht : 0 ≤ t) (h : 784 ≤ level n l κ c t) :
    49 ≤ mSq n l t ∨ 28 ≤ Real.sqrt κ*t ∨ 784 ≤ |κ*(1-c)*t| := by
  rw [level, le_max_iff, le_max_iff] at h
  rw [abs_mul, abs_of_nonneg ht]
  rcases h with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr h)

theorem high_level {n : ℕ} {l κ c : ℝ} (hn : 7 ≤ n) : 784 ≤ level n l κ c 0 := by
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  apply le_max_of_le_left
  unfold mSq
  nlinarith

theorem small_order {n : ℕ} {l : ℝ} (hn : 1 ≤ n) (h : kSq n l < 3) :
    n = 1 ∧ l^2 < 2 := by
  unfold kSq at h
  have ht : ¬ 2 ≤ n := by
    intro hh
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hh
    nlinarith [sq_nonneg l]
  have he : n = 1 := le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge ht)) hn
  rw [he] at h
  norm_num at h
  exact ⟨he, by linarith⟩

/-- At the chosen entry time all three coordinates are in their boxes and
at least one is on a tested face. Only the last three faces occur at small k. -/
theorem entry {n : ℕ} {l κ c : ℝ} (hn : 1 ≤ n) (h₆ : n ≤ 6) (hk : 10000 ≤ κ) :
    ∃ a ∈ Ioo 0 (join n l), level n l κ c a = 784 ∧
      l^2*a ∈ Icc 0 (49-(n:ℝ)^2) ∧ Real.sqrt κ*a ∈ Icc (0:ℝ) 28 ∧
      |κ*(1-c)*a| ≤ 784 ∧
      ((3 ≤ kSq n l ∧
        (l^2*a = 49-(n:ℝ)^2 ∨ Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784)) ∨
       (kSq n l < 3 ∧ n = 1 ∧ l^2*a ≤ 3/4 ∧
        (Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784))) := by
  have h₀ : level n l κ c 0 < 784 := by
    have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast h₆
    have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    simp only [level, mSq, mul_zero, add_zero, max_lt_iff]
    exact ⟨by nlinarith, by norm_num, by norm_num⟩
  have hj : 784 < level n l κ c (join n l) := by
    have hs : 100 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by norm_num; exact hk)
    have hm := mul_le_mul hs (join_bounds n l).1 (by norm_num) (Real.sqrt_nonneg _)
    exact lt_of_lt_of_le (by linarith : 784 < 28*(Real.sqrt κ * join n l))
      ((le_max_left _ _).trans (le_max_right _ _))
  have hcont : Continuous (level n l κ c) := by unfold level mSq; fun_prop
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (join_pos n l).le hcont.continuousOn
    (show (784:ℝ) ∈ Icc _ _ from ⟨h₀.le, hj.le⟩)
  have ha₀ : 0 < a := ha.1.lt_of_ne fun h => h₀.ne (h.symm ▸ he)
  have haj : a < join n l := ha.2.lt_of_ne fun h => hj.ne (h ▸ he.symm)
  have hu := he.le
  rw [level, max_le_iff, max_le_iff, mSq] at hu
  obtain ⟨hm, hv, hc⟩ := hu
  have hc' : |κ*(1-c)*a| ≤ 784 := by rwa [abs_mul, abs_of_nonneg ha₀.le]
  have hl : l^2*a ≤ 49-(n:ℝ)^2 := by linarith
  have hv' : Real.sqrt κ*a ≤ 28 := by linarith
  have hface : l^2*a = 49-(n:ℝ)^2 ∨ Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784 := by
    rcases level_active ha₀.le he.ge with h | h | h
    · unfold mSq at h
      exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (le_antisymm hv' h))
    · exact Or.inr (Or.inr (le_antisymm hc' h))
  refine ⟨a, ⟨ha₀, haj⟩, he, ⟨by positivity, hl⟩, ⟨by positivity, hv'⟩, hc', ?_⟩
  rcases le_or_gt 3 (kSq n l) with h | h
  · exact Or.inl ⟨h, hface⟩
  obtain ⟨ho, hL⟩ := small_order hn h
  rw [join, if_neg h.not_ge] at haj
  have hb : l^2*a ≤ 3/4 := by
    have := mul_le_mul hL.le haj.le ha₀.le (by norm_num)
    linarith
  refine Or.inr ⟨h, ho, hb, hface.resolve_left ?_⟩
  rw [ho]
  norm_num
  linarith

theorem lambda_strict {κ c : ℝ} (hk : 0 < κ) : StrictMonoOn (lambda κ c) (Ici 0) := by
  intro a ha b _ hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left hab.le _) hk.le)) ha)
    (mul_lt_mul_of_pos_right hab (Real.sqrt_pos.mpr (by positivity)))

theorem lambda_join {n : ℕ} {l κ c : ℝ} (hk : 10000 ≤ κ) :
    35 < lambda κ c (1-join n l) ∧
    (kSq n l < 3 → 49 < lambda κ c (1-join n l)) := by
  have hp : 0 < κ := by linarith
  have hprod := mul_nonneg hp.le (abs_nonneg c)
  by_cases h : 3 ≤ kSq n l
  · have h' : 70 < Real.sqrt (κ*(1/2+|c|)) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    refine ⟨?_, fun hlt => (h.not_gt hlt).elim⟩
    norm_num [lambda, join, h]
    linarith
  · have h' : 79 < Real.sqrt (κ*(5/8+|c|)) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    norm_num [lambda, join, h]
    constructor <;> intros <;> linarith

/-- The cap and ray alternatives pick the last permissible y. -/
theorem matching {n : ℕ} {l κ c : ℝ} (hk : 10000 ≤ κ) :
    ∃ y ∈ Ioc 0 (1-join n l), lambda κ c y ≤ 128 ∧
      (y = 1-join n l ∨ lambda κ c y = 128) ∧
      35 < lambda κ c y ∧ (kSq n l < 3 → 49 < lambda κ c y) ∧
      ∀ s ∈ Icc 0 (1-join n l), lambda κ c s ≤ 128 → s ≤ y := by
  have hj : 0 < 1-join n l := by linarith [(join_bounds n l).2]
  rcases le_or_gt (lambda κ c (1-join n l)) 128 with h | h
  · have hlow := lambda_join (n := n) (l := l) (c := c) hk
    exact ⟨_, ⟨hj, le_rfl⟩, h, Or.inl rfl, hlow.1, hlow.2, fun _ hs _ => hs.2⟩
  have hcont : Continuous (lambda κ c) := by unfold lambda; fun_prop
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hj.le hcont.continuousOn
    (show (128:ℝ) ∈ Icc _ _ from ⟨by norm_num [lambda], h.le⟩)
  have hy₀ : 0 < y := hy.1.lt_of_ne fun h => by rw [← h] at he; norm_num [lambda] at he
  refine ⟨y, ⟨hy₀, hy.2⟩, he.le, Or.inr he, by rw [he]; norm_num,
    fun _ => by rw [he]; norm_num, ?_⟩
  intro s hs hs'
  exact le_of_not_gt fun hys => (lambda_strict (c := c) (by linarith : 0 < κ)
    hy₀.le hs.1 hys).not_ge (hs'.trans he.ge)

theorem match_width {n : ℕ} {l κ c y : ℝ} (hk : 10000 ≤ κ)
    (hwidth : (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ)
    (hy : 0 < y) (hlam : lambda κ c y ≤ 128) : Real.sqrt (kSq n l)*y < 49 := by
  have hp : 0 < κ := by linarith
  have hh : κ*y^3 ≤ 128^2 := calc
    κ*y^3 ≤ y^2 * (κ*(y+|c|)) := by
      nlinarith only [mul_nonneg (sq_nonneg y) (mul_nonneg hp.le (abs_nonneg c))]
    _ = (lambda κ c y)^2 := by unfold lambda; rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ 128^2 := pow_le_pow_left₀ (mul_nonneg hy.le (Real.sqrt_nonneg _)) hlam 2
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow]
  calc
    _ < (189/100:ℝ)^3 * κ * y^3 := mul_lt_mul_of_pos_right hwidth (by positivity)
    _ ≤ (189/100:ℝ)^3 * 128^2 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ < 49^3 := by norm_num

end Pipeflow.Contour
