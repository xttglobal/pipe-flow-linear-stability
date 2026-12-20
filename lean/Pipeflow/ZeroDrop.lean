/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Pipeflow.ZeroCurrent
import Pipeflow.ZeroVariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Pipeflow

open Set ComplexConjugate

/-- A mean value point for the squared modulus on the second half gives
enough room to estimate the current variance to its left. -/
private theorem currentGrowth {a b q : ℝ} {F H G H' G' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hq : 0 ≤ q)
    (hF : ContinuousOn F (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hFn : ∀ x ∈ Icc a b, 0 ≤ F x) (hHn : ∀ x ∈ Icc a b, 0 ≤ H x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (H x / x) x ∧
      HasDerivAt H (H' x) x ∧ HasDerivAt G (G' x) x)
    (hl : ∀ x ∈ Ioo a b, 2 * G x ^ 2 ≤ H' x * F b)
    (hs : ∀ x ∈ Ioo a b, q ≤ |G' x|) :
    (b-a)^4 * q^2 / 96 ≤ F b ^ 2 := by
  let m := (a+b)/2
  have ham : a < m := by unfold m; linarith
  have hmb : m < b := by unfold m; linarith
  have hfb := hFn b (right_mem_Icc.mpr hab.le)
  obtain ⟨t, ht, hft⟩ := exists_hasDerivAt_eq_slope F (fun x => H x / x) hmb
    (hF.mono (Icc_subset_Icc ham.le le_rfl))
    (fun x hx => (hd x ⟨ham.trans hx.1, hx.2⟩).1)
  have hat := ham.trans ht.1
  have hft' : H t * (b-m) ≤ F b := by
    have hle := le_div_self (hHn t ⟨hat.le, ht.2.le⟩) (ha.trans_lt hat) (ht.2.le.trans hb)
    rw [hft, le_div_iff₀ (sub_pos.mpr hmb)] at hle
    exact hle.trans (sub_le_self _ (hFn m ⟨ham.le, hmb.le⟩))
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2.le
  have hvar := currentVariance hat.le hq (hG.mono hsub) (by
    intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv
    · simp
    have hi : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 (hsub hv).2
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope G G' huv
      (hG.mono (Icc_subset_Icc hu.1 (hsub hv).2)) (fun x hx => (hd x (hi hx)).2.2)
    have h := hs x (hi hx)
    rwa [he, abs_div, abs_of_pos (sub_pos.mpr huv), le_div_iff₀ (sub_pos.mpr huv)] at h)
  have hφ : ContinuousOn (fun x => 2 * G x ^ 2) (Icc a t) :=
    continuousOn_const.mul ((hG.mono hsub).pow 2)
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := fun x => H' x * F b) hat.le ((hH.mono hsub).mul (continuousOn_const (c := F b)))
    (fun x hx => ((hd x ⟨hx.1, hx.2.trans ht.2⟩).2.1.mul_const _).hasDerivWithinAt)
    hφ.integrableOn_Icc (fun x hx => hl x ⟨hx.1, hx.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const_mul, Pi.mul_apply, Pi.mul_apply] at hint
  have hlo : 2 * ((m-a)^3 * q^2 / 12) ≤ H t * F b := by
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ham.le) (show m - a ≤ t - a by linarith only [ht.1]) 3
    have hq' := mul_le_mul_of_nonneg_right hpow (sq_nonneg q)
    have h0 := mul_nonneg (hHn a (left_mem_Icc.mpr hab.le)) hfb
    linarith only [hq', hvar, hint, h0]
  calc
    (b-a)^4 * q^2 / 96 = 2 * ((m-a)^3 * q^2 / 12) * (b-m) := by unfold m; ring
    _ ≤ H t * F b * (b-m) := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hmb.le)
    _ = H t * (b-m) * F b := by ring
    _ ≤ F b ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hft' hfb

private theorem dropArithmetic {A B d k : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : 0 < k)
    (hlen : 13 / Real.sqrt k ≤ d) (hg : d^4 * (k * A^2 / 4)^2 / 96 ≤ (B^2)^2) :
    A ≤ B / 2 := by
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr hk)).mp hlen
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) h 2
  rw [mul_pow, Real.sq_sqrt hk.le] at h2
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13^2) h2 2
  apply (pow_le_pow_iff_left₀ hA (by positivity : 0 ≤ B / 2) (by decide : (4 : ℕ) ≠ 0)).mp
  linarith only [hg, mul_le_mul_of_nonneg_right h4 (show 0 ≤ A^4 by positivity),
    show 0 ≤ A^4 by positivity]

/-- Across a sufficiently long interval separated from the critical radius,
the modulus of the regular solution increases by at least a factor of two. -/
theorem zeroDrop {L κ c a b Q : ℝ} {Ω p : ℝ → ℂ}
    (h : ZeroRadial L κ c Ω p) (hL : 0 ≤ L) (hk : 0 < κ) (hQ : 0 < Q)
    (hm : MonotoneOn (fun t => ‖Ω t‖) (Icc 0 1))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (p x * conj (Ω x)).re)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hsep : (∀ x ∈ Icc a b, Q ≤ 1-x-c) ∨ (∀ x ∈ Icc a b, 1-x-c ≤ -Q))
    (hlen : 13/Real.sqrt (κ*Q) ≤ b-a) : ‖Ω a‖ ≤ ‖Ω b‖ /2 := by
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hJ := (h.2.1.mono hsub).mul (Complex.continuous_conj.comp_continuousOn (h.1.mono hsub))
  apply dropArithmetic (norm_nonneg _) (norm_nonneg _) (mul_pos hk hQ) hlen
  refine currentGrowth (H := fun x => 2 * (p x * conj (Ω x)).re)
    (H' := fun x => 2 * ‖p x‖ ^ 2 / x + (1/x+L) * ‖Ω x‖ ^ 2 / 2)
    (G := fun x => (p x * conj (Ω x)).im) (G' := fun x => κ * (1-x-c) * ‖Ω x‖ ^ 2 / 4)
    (F := fun x => ‖Ω x‖ ^ 2) ha hab hb (by positivity)
    ((h.1.mono hsub).norm.pow 2) (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hJ))
    (Complex.continuous_im.comp_continuousOn hJ) (fun _ _ => sq_nonneg _)
    (fun x hx => mul_nonneg (by norm_num) (hn x (hsub hx))) ?_ ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha hb hx
    obtain ⟨hd, hp⟩ := h.2.2.2.2.1 x hx'
    exact zeroCurrent hx'.1 hd hp
  · intro x hx
    have hx0 := ha.trans_lt hx.1
    have hx1 := hx.2.le.trans hb
    have hnorm := hm (hsub (Ioo_subset_Icc_self hx)) (hsub (right_mem_Icc.mpr hab.le)) hx.2.le
    have him := (Complex.abs_im_le_norm (p x * conj (Ω x))).trans
      (show ‖p x * conj (Ω x)‖ ≤ ‖p x‖ * ‖Ω b‖ by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    have him2 := sq_le_sq.mpr (him.trans (le_abs_self _))
    calc
      2 * (p x * conj (Ω x)).im ^ 2 ≤ 2 * ‖p x‖ ^ 2 * ‖Ω b‖ ^ 2 := by linarith only [him2]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_div_self (by positivity : 0 ≤ 2 * ‖p x‖ ^ 2) hx0 hx1).trans
          (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
  · intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hs : Q ≤ |1-x-c| := by
      rcases hsep with hs | hs
      · exact (hs x hx').trans (le_abs_self _)
      · exact (show Q ≤ -(1-x-c) by linarith only [hs x hx']).trans (neg_le_abs _)
    have hnorm := hm (hsub (left_mem_Icc.mpr hab.le)) (hsub hx') hx.1.le
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg (sq_nonneg ‖Ω x‖),
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hs hk.le)
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (by positivity)) (by norm_num)

#print axioms zeroDrop

end Pipeflow
