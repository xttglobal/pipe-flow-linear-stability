/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourSepAxis
import Pipeflow.ContourSepThreshold
import Pipeflow.ContourSepIncrease

/-! # Separation of the axis and wall planes at large products -/
namespace Pipeflow
open Set Filter Contour
open scoped Topology

/-- The form starts positive and increases on each nonempty segment. At the match the wall form is negative. -/
theorem contourSeparation
    (hstart : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → n ≤ 6 → 0 < κ →
      ∀ a ∈ Ioo 0 (Contour.join n l),
        l^2*a ∈ Icc 0 (49-(n:ℝ)^2) → Real.sqrt κ*a ∈ Icc (0:ℝ) 28 →
        |κ*(1-c)*a| ≤ 784 →
        ((3 ≤ kSq n l ∧
          (l^2*a = 49-(n:ℝ)^2 ∨ Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784)) ∨
         (kSq n l < 3 ∧ n = 1 ∧ l^2*a ≤ 3/4 ∧
          (Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784))) →
        ∀ q : ℂ → SixState,
          (∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
          (∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
            ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x) →
          q (path n l a) ≠ 0 → 0 < first n l κ c q a)
    (hderiv : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ → |c| ≤ 3 →
      ∀ q : ℂ → SixState,
        (∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
        (∀ t ∈ Ioc 0 (Contour.join n l),
          (49 ≤ mSq n l t ∨ 28 ≤ Real.sqrt κ*t ∨ 784 ≤ |κ*(1-c)*t|) →
          q (path n l t) ≠ 0 →
          ((∃ a ∈ Ico 0 t, 49 ≤ mSq n l a ∨ 28 ≤ Real.sqrt κ*a ∨ 784 ≤ |κ*(1-c)*a|) →
            ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (first n l κ c q) d (Iic t) t) ∧
          (t < Contour.join n l →
            ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (first n l κ c q) d (Ici t) t)) ∧
        (∀ y ∈ Ioc 0 (1-Contour.join n l), lambda κ c y ≤ 128 →
          (∀ s ∈ Icc 0 (1-Contour.join n l), lambda κ c s ≤ 128 → s ≤ y) →
          ∀ t ∈ Icc (Contour.join n l) (1-y), q (path n l t) ≠ 0 →
            (Contour.join n l < t →
              ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (second n l κ c q) d (Iic t) t) ∧
            (t < 1-y →
              ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (second n l κ c q) d (Ici t) t)))
    (hwall : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ → |c| ≤ 3 →
      ∀ y ∈ Ioc 0 (1-Contour.join n l), lambda κ c y ≤ 128 →
        (y = 1-Contour.join n l ∨ lambda κ c y = 128) →
        35 < lambda κ c y → (kSq n l < 3 → 49 < lambda κ c y) →
        Real.sqrt (kSq n l)*y < 49 →
        ∀ q : ℂ → SixState,
          (∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
          q 1 0 = 0 → q 1 2 = 0 → q 1 5 = 0 →
          q (path n l (1-y)) ≠ 0 → second n l κ c q (1-y) < 0)
    {l κ c : ℝ} {n : ℕ} (hl : 0 < l) (hn : 1 ≤ n) (hk : 10000 ≤ κ)
    (hwidth : (Real.sqrt ((n:ℝ)^2 + l^2))^3 < (189/100 : ℝ)^3 * κ) (hc : |c| ≤ 3)
    {Y Ω W : ℝ → ℂ} (hm : SixMode n l κ c Y Ω W)
    (hcont : ∃ q, ContinuedSix n l κ c Y Ω W q) : False := by
  obtain ⟨q, hq₀, hqct, hs, htr, hg⟩ := hcont
  have hsol : ∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v :=
    fun x hx => (hs x hx).2
  have hne (t : ℝ) (ht : 0 < t) : q (path n l t) ≠ 0 :=
    (hs (path n l t) (by rw [path_re]; exact ht)).1
  change (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ at hwidth
  obtain ⟨h₁, h₂⟩ := hderiv n l κ c hl hn hk hwidth hc q hsol
  have hj := Contour.join_pos n l
  have hfst : 0 < first n l κ c q (Contour.join n l) := by
    obtain ⟨a, ha, hlev, hbase⟩ : ∃ a ∈ Ico 0 (Contour.join n l),
        784 ≤ level n l κ c a ∧ 0 ≤ first n l κ c q a := by
      rcases le_or_gt n 6 with h₆ | h₇
      · obtain ⟨a, ha, he, hL, hv, hd, hface⟩ := entry (l := l) (c := c) hn h₆ hk
        exact ⟨a, ⟨ha.1.le, ha.2⟩, he.ge, (hstart n l κ c hl hn h₆ (by linarith) a ha
          hL hv hd hface q hsol hg (hne a ha.1)).le⟩
      · exact ⟨0, ⟨le_rfl, hj⟩, high_level h₇, (axis_zero hq₀).ge⟩
    have hact (t : ℝ) (ht : a ≤ t) :=
      level_active (ha.1.trans ht) (hlev.trans (level_mono n l κ c ht))
    refine lt_of_le_of_lt hbase (contourIncrease ha.2 ?_ ?_ ?_)
    · rcases ha.1.eq_or_lt with h | ha₀
      · subst a
        exact axis_continuous hn hqct
      · obtain ⟨_, _, hd⟩ := (h₁ a ⟨ha₀, ha.2.le⟩ (hact a le_rfl) (hne a ha₀)).2 ha.2
        exact hd.continuousWithinAt
    · intro t ht
      have ht₀ := ha.1.trans_lt ht.1
      exact (h₁ t ⟨ht₀, ht.2⟩ (hact t ht.1.le) (hne t ht₀)).1 ⟨a, ⟨ha.1, ht.1⟩, hact a le_rfl⟩
    · intro t ht
      have ht₀ := ha.1.trans_lt ht.1
      exact (h₁ t ⟨ht₀, ht.2.le⟩ (hact t ht.1.le) (hne t ht₀)).2 ht.2
  obtain ⟨y, hy, hlam, hface, h₃₅, h₄₉, hmax⟩ := matching (n := n) (l := l) (c := c) hk
  have hleft : Contour.join n l ≤ 1-y := by linarith [hy.2]
  have hjoin : 0 < second n l κ c q (Contour.join n l) := by rw [agreement]; exact hfst
  have hpos : 0 < second n l κ c q (1-y) := by
    rcases hleft.eq_or_lt with h | h
    · rw [← h]
      exact hjoin
    have hd := h₂ y hy hlam hmax
    refine hjoin.trans (contourIncrease h ?_ ?_ ?_)
    · obtain ⟨_, _, h'⟩ := (hd _ ⟨le_rfl, h.le⟩ (hne _ hj)).2 h
      exact h'.continuousWithinAt
    · intro t ht
      exact (hd t ⟨ht.1.le, ht.2⟩ (hne t (hj.trans ht.1))).1 ht.1
    · intro t ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩ (hne t (hj.trans ht.1))).2 ht.2
  obtain ⟨_, _, _, hY, hW, hdW, _, _⟩ := hm
  have hq₁ := htr 1 (right_mem_Ioc.mpr zero_lt_one)
  rw [Complex.ofReal_one, one_pow] at hq₁
  have hw : q 1 0 = 0 ∧ q 1 2 = 0 ∧ q 1 5 = 0 := by
    rw [hq₁]
    exact ⟨hY, hW, hdW⟩
  exact (hwall n l κ c hl hn hk hwidth hc y hy hlam hface h₃₅ h₄₉
    (match_width hk hwidth hy.1 hlam) q hsol hw.1 hw.2.1 hw.2.2
    (hne _ (hj.trans_le hleft))).not_ge hpos.le

#print axioms contourSeparation
end Pipeflow
