/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroComparison
import Pipeflow.ZeroInterior
import Pipeflow.ZeroIntegral
import Pipeflow.ZeroTerminal
import Pipeflow.EndExistence
import Pipeflow.ZeroCutoff
import Pipeflow.ZeroOrthogonal

namespace Pipeflow
open Set
open scoped ComplexConjugate

/-- The product inequalities on the two faces for both signs exclude a zero of the terminal integral. -/
theorem zeroNonzero
    (hsign : ∀ y b w σ lam : ℝ, 0 < y → y ≤ 5/8 → 0 ≤ b → b ≤ 15 →
      0 ≤ w → w ≤ 1 → (σ = 1 ∨ σ = -1) → 0 ≤ lam → lam ≤ 56 →
      (y = 5/8 ∨ lam = 56) → ∀ A B C D,
      EndColumn y b w σ lam 1 0 A → EndColumn y b w σ lam 0 1 B →
      EndColumn y b w σ 0 1 0 C → EndColumn y b w σ 0 0 1 D →
      ProductSigns (endAllowance y) A B C D)
    {l κ c : ℝ} (hk : 0 < κ) (hl : 0 ≤ l) (hlk : l^3 ≤ κ)
    {Ω p J q : ℝ → ℂ} (h : ZeroRadial (l^2) κ c Ω p) (hj : ZeroRadial (l^2) 0 0 J q) :
    endProduct Ω J ≠ 0 := by
  obtain ⟨y, hy, hcap, hb, hlam, hcut⟩ := zeroCutoff (c := c) hk hl hlk
  have hy1 : y ≤ 1 := by linarith only [hcap]
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : endX y t ∈ Ioc (0:ℝ) 1 := by
    unfold endX
    exact ⟨by linarith only [hcap, mul_nonneg hy.le ht.1],
      by linarith only [mul_le_mul_of_nonneg_left ht.2 hy.le]⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have he := Ioc_subset_Icc_self (hx 0 h0)
  obtain ⟨_, hp, hn⟩ := zeroMonotone (sq_nonneg l) h
  obtain ⟨hm, hq, hjn⟩ := zeroMonotone (sq_nonneg l) hj
  apply integralNonzero hy hy1 h.1 hj.1 hm (zeroInterior h (sq_nonneg l) hk hy hcap hcut)
  have hf := zeroRescale hk.le hy hcap h
  have hg := rescaleComparison hy hcap hj (y/(y+|c|)) (endSign c)
  have hf' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := norm_pos_iff.mp (hn _ (hx t ht))
  have hg' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := norm_pos_iff.mp (hjn _ (hx t ht))
  obtain ⟨A, hA⟩ := endColumns hy hcap hf hf' 1 0
  obtain ⟨B, hB⟩ := endColumns hy hcap hf hf' 0 1
  obtain ⟨C, hC⟩ := endColumns hy hcap hg hg' 1 0
  obtain ⟨D, hD⟩ := endColumns hy hcap hg hg' 0 1
  have hw : y / (y+|c|) ≤ 1 := (div_le_one (by positivity : 0 < y+|c|)).mpr
    (le_add_of_nonneg_right (abs_nonneg _))
  have hσ : endSign c = 1 ∨ endSign c = -1 := by unfold endSign; split <;> simp
  have ht := hsign y _ _ _ _ hy hcap (mul_nonneg hl hy.le) hb (by positivity) hw hσ
    (mul_nonneg hy.le (Real.sqrt_nonneg _)) hlam hcut A B C D hA hB hC hD
  have hM : 0 ≤ endAllowance y := by unfold endAllowance; split <;> norm_num
  have ht' := terminalBound hf hg (hf' 0 h0) (hg' 0 h0)
    (by rw [mul_assoc, Complex.re_ofReal_mul]; exact mul_nonneg hy.le (hp _ he))
    (by rw [mul_assoc, Complex.re_ofReal_mul]; exact mul_nonneg hy.le (hq _ he))
    (by rw [mul_assoc, Complex.im_ofReal_mul, comparisonCurrent hj he, mul_zero])
    hA hB hC hD hM ht
  simpa only [endX, mul_zero, add_zero] using ht'

end Pipeflow
