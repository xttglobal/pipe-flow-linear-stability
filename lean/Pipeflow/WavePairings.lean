/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.YPairing
import Pipeflow.OmegaPairing
import Pipeflow.NormalizeMode

/-! # The normalized estimates of Section 4 -/
namespace Pipeflow
open Set

private lemma cancelRoot {a b f : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f)
    (h : b*f ≤ a*Real.sqrt f) : b*Real.sqrt f ≤ a := by
  rcases hf.eq_or_lt with rfl | hf
  · simpa using ha
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hf)).mp
  rwa [mul_assoc, ← sq, Real.sq_sqrt hf.le]

theorem wavePairings : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 0 < κ → ∀ Y Ω W,
      SixMode n l κ c Y Ω W → (∃ r ∈ Ioo (0:ℝ) 1, W r ≠ 0) →
      ∃ w u A : ℝ, (n:ℝ) ≤ w ∧ 0 ≤ u ∧ A = 4*κ + 4*l^2*w/n ∧
        (n:ℝ)*w^2 ≤ κ+u*w ∧ ((n:ℝ)^2+l^2)*u ≤ A ∧
        (dirichletSq n+l^2)*u ≤ A ∧ (n:ℝ)^2*dirichletSq n ≤ ((n:ℝ)^2+l^2)*w^2 ∧
        -2/(n:ℝ)^2 - u*w/(n*κ) ≤ c ∧ c ≤ 1 + u*w/(n*κ) ∧
        (0 < speedDistance c → κ*speedDistance c*u ≤ A + (l/n)*Real.sqrt (A*u)) := by
  intro n l κ c hn hl hk y o w hm hw
  obtain ⟨Y, Ω, W, h, he⟩ := normalizeMode hn hm hw
  obtain ⟨t, ht⟩ := h.2.1.wt hn l
  obtain ⟨f, hf⟩ := h.1.mass
  obtain ⟨m, hm'⟩ := h.1.ye hn l
  have ht' := ht.nonneg fun r _ => weighted_nn hn l Ω r
  have hf' := hf.nonneg fun r _ => radMass_nn Y r
  obtain ⟨hw₁, hw₂⟩ := omegaLower hn h he ht
  obtain ⟨hw₃, hs₁, hs₂⟩ := omegaPairing hn hk h he ht hf
  obtain ⟨hu₁, hu₂⟩ := yPairing hn hl hk h he ht hf hm'
  obtain ⟨hj, hn₂⟩ := massLower hn h.1 h.2.2.2.1 hf hm'
  let A := 4*κ + 4*l^2*Real.sqrt t/n
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨Real.sqrt t, Real.sqrt f, A, hw₁, Real.sqrt_nonneg _, rfl, ?_,
    cancelRoot hA hf' (hn₂.trans hu₁), cancelRoot hA hf' (hj.trans hu₁), ?_, hs₁, hs₂, ?_⟩
  · rwa [Real.sq_sqrt ht']
  · rwa [Real.sq_sqrt ht']
  intro hd
  apply cancelRoot (by positivity) hf'
  rw [add_mul, mul_assoc (l / n)]
  exact (hu₂ hd).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu₁) (Real.sqrt_nonneg _)) (by positivity)))

#print axioms wavePairings
end Pipeflow
