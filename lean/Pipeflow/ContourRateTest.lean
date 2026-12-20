/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRateMatrix

namespace Pipeflow.Contour
open Set

/-- Apply the two Hermitian tests to the tangent of a solution on each active side. -/
theorem positiveRates
    (hderiv : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ → |c| ≤ 3 →
      (∀ t ∈ Ioc 0 (Contour.join n l),
        (49 ≤ mSq n l t ∨ 28 ≤ Real.sqrt κ*t ∨ 784 ≤ |κ*(1-c)*t|) →
        ∀ u v : SixState, u ≠ 0 → SixAt n l κ c (path n l t) u v →
        ((∃ a ∈ Ico 0 t, 49 ≤ mSq n l a ∨ 28 ≤ Real.sqrt κ*a ∨ 784 ≤ |κ*(1-c)*a|) →
          0 < firstMatrix n l κ c t false u v) ∧
        (t < Contour.join n l → 0 < firstMatrix n l κ c t true u v)) ∧
      (∀ y ∈ Ioc 0 (1-Contour.join n l), lambda κ c y ≤ 128 →
        (∀ s ∈ Icc 0 (1-Contour.join n l), lambda κ c s ≤ 128 → s ≤ y) →
        ∀ t ∈ Icc (Contour.join n l) (1-y),
          ∀ u v : SixState, u ≠ 0 → SixAt n l κ c (path n l t) u v →
          (Contour.join n l < t → 0 < secondMatrix n l κ c t false u v) ∧
          (t < 1-y → 0 < secondMatrix n l κ c t true u v))) :
    ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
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
              ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (second n l κ c q) d (Ici t) t)) := by
  intro n l κ c hl hn hk hw hc q hq
  obtain ⟨h₁,h₂⟩ := hderiv n l κ c hl hn hk hw hc
  have hk' : 0 < κ := lt_of_lt_of_le (by norm_num) hk
  constructor
  · intro t ht hcut hnz
    obtain ⟨v,hv,he⟩ := hq (path n l t) (by rw [path_re]; exact ht.1)
    obtain ⟨hL,hR⟩ := h₁ t ht hcut _ v hnz he
    constructor
    · intro ha
      exact ⟨_,hL ha,hasFirst (b := false) hn hk'.le ht (by simp) hv⟩
    · intro ha
      exact ⟨_,hR ha,hasFirst (b := true) hn hk'.le ht (fun _ => ha) hv⟩
  · intro y hy hy' hm t ht hnz
    have ht' : t ∈ Ico (Contour.join n l) 1 := ⟨ht.1,ht.2.trans_lt (sub_lt_self _ hy.1)⟩
    obtain ⟨v,hv,he⟩ := hq (path n l t) (by rw [path_re]; exact (join_pos n l).trans_le ht.1)
    obtain ⟨hL,hR⟩ := h₂ y hy hy' hm t ht _ v hnz he
    constructor
    · intro ha
      exact ⟨_,hL ha,hasSecond (b := false) hn hk' ht' (fun _ => ha) hv⟩
    · intro ha
      exact ⟨_,hR ha,hasSecond (b := true) hn hk' ht' (by simp) hv⟩

end Pipeflow.Contour
