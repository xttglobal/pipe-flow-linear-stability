/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A regular comparison solution

For a = L/4 we use two power series F and B with (xF)' = B and B' = a F.
This leaves the square root out of the convergence and differentiation arguments.
-/

noncomputable section

namespace Pipeflow
open Set

namespace Comparison

private def t (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a ^ n * x ^ n / n.factorial / n.factorial

private def u (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  t a n x / (n + 1 : ℝ)

private def F (a x : ℝ) : ℝ := ∑' n, u a n x
private def B (a x : ℝ) : ℝ := ∑' n, t a n x

private lemma bound {a x r : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ r) (n : ℕ) :
    ‖t a n x‖ ≤ (a * r) ^ n / n.factorial := by
  have hn : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [t, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg ha,
    Nat.abs_cast, mul_pow]
  refine (div_le_self (by positivity) hn).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity))
    (by positivity)

private lemma boundU {a x r : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ r) (n : ℕ) :
    ‖u a n x‖ ≤ (a * r) ^ n / n.factorial := by
  rw [u, norm_div, Real.norm_eq_abs ((n : ℝ) + 1), abs_of_nonneg (by positivity)]
  exact (div_le_self (norm_nonneg _) (by simp)).trans (bound ha hx n)

private lemma derivT (a x : ℝ) (n : ℕ) :
    HasDerivAt (t a (n + 1)) (a * u a n x) x := by
  refine ((((hasDerivAt_pow (n + 1) x).const_mul (a ^ (n + 1))).div_const
    ((n + 1).factorial : ℝ)).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
  simp only [u, t, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, pow_succ]
  field_simp

private lemma derivXU (a x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => y * u a n y) (t a n x) x := by
  have e : (fun y => y * u a n y) =
      fun y : ℝ => a ^ n * y ^ (n + 1) / n.factorial / n.factorial / (n + 1 : ℝ) := by
    funext y
    unfold u t
    rw [pow_succ]
    ring
  rw [e]
  refine (((((hasDerivAt_pow (n + 1) x).const_mul (a ^ n)).div_const
    (n.factorial : ℝ)).div_const (n.factorial : ℝ)).div_const (n + 1 : ℝ)).congr_deriv ?_
  simp only [t, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

private lemma auxMem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ Ioo (-2 : ℝ) 2 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma derivB {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (B a) (a * F a x) x := by
  have e : B a = fun y => 1 + ∑' n : ℕ, t a (n + 1) y := by
    funext y
    have hs : Summable (fun n => t a n y) :=
      (NormedSpace.expSeries_div_summable (a * |y|)).of_norm_bounded
        (bound ha (le_refl |y|))
    unfold B
    rw [hs.tsum_eq_zero_add]
    simp [t]
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => t a (n + 1)) (g' := fun n y => a * u a n y)
    ((NormedSpace.expSeries_div_summable (a * 2)).mul_left a)
    isOpen_Ioo (convex_Ioo (-2 : ℝ) 2).isPreconnected
    (fun n y _ => derivT a y n)
    (fun n y hy => by
      rw [norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (boundU ha (abs_lt.mpr hy).le n) ha)
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) (by simp [t]) (auxMem hx)
  rw [e, F, ← tsum_mul_left]
  exact h.const_add 1

private lemma derivXF {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => y * F a y) (B a x) x := by
  simp only [F, B, ← tsum_mul_left]
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => y * u a n y) (g' := t a)
    (NormedSpace.expSeries_div_summable (a * 2))
    isOpen_Ioo (convex_Ioo (-2 : ℝ) 2).isPreconnected
    (fun n y _ => derivXU a y n) (fun n _ hy => bound ha (abs_lt.mpr hy).le n)
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) (by simp) (auxMem hx)

private def J (a x : ℝ) := Real.sqrt x * F a x
private def q (a x : ℝ) := Real.sqrt x * B a x - J a x / 2

private lemma derivs {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (J (L / 4)) (q (L / 4) x / x) x ∧
    HasDerivAt (q (L / 4)) ((1 / x + L) * J (L / 4) x / 4) x := by
  have ha : 0 ≤ L / 4 := by positivity
  have h := Ioo_subset_Icc_self hx
  have hp := hx.1
  have hs : HasDerivAt Real.sqrt (Real.sqrt x / (2 * x)) x := by
    refine (Real.hasDerivAt_sqrt hp.ne').congr_deriv ?_
    have hsp := Real.sqrt_pos.2 hp
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  have hf : HasDerivAt (F (L / 4)) ((B (L / 4) x - F (L / 4) x) / x) x := by
    refine (((derivXF ha h).div (hasDerivAt_id' x) hp.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
    · filter_upwards [lt_mem_nhds hp] with y hy
      exact (mul_div_cancel_left₀ _ hy.ne').symm
  have hj : HasDerivAt (J (L / 4)) (q (L / 4) x / x) x := by
    refine (hs.mul hf).congr_deriv ?_
    unfold q J
    ring
  refine ⟨hj, ((hs.mul (derivB ha h)).sub (hj.div_const 2)).congr_deriv ?_⟩
  unfold q J
  ring

private lemma regular {L : ℝ} (hL : 0 ≤ L) :
    ZeroRadial L 0 0 (fun x => J (L / 4) x) (fun x => q (L / 4) x) := by
  have ha : 0 ≤ L / 4 := by positivity
  have hc : ContinuousOn (F (L / 4)) (Icc 0 1) := by
    refine continuousOn_tsum (f := u (L / 4)) (fun n => ?_)
      (NormedSpace.expSeries_div_summable (L / 4 * 1))
      (fun n x hx => boundU ha ((abs_of_nonneg hx.1).le.trans hx.2) n)
    unfold u t
    fun_prop
  have hb : ContinuousOn (B (L / 4)) (Icc 0 1) :=
    fun _ hx => (derivB ha hx).continuousAt.continuousWithinAt
  have hj : ContinuousOn (J (L / 4)) (Icc 0 1) := Real.continuous_sqrt.continuousOn.mul hc
  have hq : ContinuousOn (q (L / 4)) (Icc 0 1) :=
    (Real.continuous_sqrt.continuousOn.mul hb).sub (hj.div_const 2)
  refine ⟨Complex.continuous_ofReal.comp_continuousOn' hj,
    Complex.continuous_ofReal.comp_continuousOn' hq, by simp [J], by simp [q, J], ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁, h₂⟩ := derivs hL hx
    constructor
    · simpa only [Complex.ofReal_div] using h₁.ofReal_comp
    · simpa using h₂.ofReal_comp
  · intro d hd
    obtain ⟨x, hp, hxd⟩ := exists_between hd
    have hu : Summable (fun n => u (L / 4) n x) :=
      (NormedSpace.expSeries_div_summable (L / 4 * |x|)).of_norm_bounded
        (boundU ha (le_refl |x|))
    have hf : 0 < F (L / 4) x :=
      hu.tsum_pos (fun n => by unfold u t; positivity) 0 (by simp [u, t])
    exact ⟨x, ⟨hp, hxd⟩, Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.2 hp) hf).ne'⟩

end Comparison

theorem comparisonExists (L : ℝ) (hL : 0 ≤ L) : ∃ J q, ZeroRadial L 0 0 J q :=
  ⟨_, _, Comparison.regular hL⟩

#print axioms comparisonExists

end Pipeflow
