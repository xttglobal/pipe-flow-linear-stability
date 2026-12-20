/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.GlobalSixOperator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique

/-! # Uniqueness on intervals separated from the axis -/
noncomputable section
namespace Pipeflow.GlobalSix

open Set Filter
open scoped Topology

def state (Y Ω W : ℝ → ℂ) (r : ℝ) : SixState :=
  ![Y r, Ω r, W r, euler Y r, euler Ω r, euler W r]

def velocity (Y Ω W : ℝ → ℂ) (r : ℝ) : SixState :=
  ![deriv Y r, deriv Ω r, deriv W r, deriv (euler Y) r, deriv (euler Ω) r, deriv (euler W) r]

/-- The coefficient in the original radius. -/
def radial (n : ℕ) (l κ c : ℝ) (r : ℝ) : SixState →L[ℂ] SixState :=
  (2*(r:ℂ)) • matrix n l κ c ((r:ℂ)^2)

variable {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ} {r : ℝ}

lemma sq_right (hr : 0 < r) : 0 < ((r:ℂ)^2).re := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos hr _

lemma state_deriv (hm : SixMode n l κ c Y Ω W) (r : ℝ) :
    HasDerivAt (state Y Ω W) (velocity Y Ω W r) r := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hm.1.1.differentiable (by simp) r).hasDerivAt
  · exact (hm.2.1.1.differentiable (by simp) r).hasDerivAt
  · exact (hm.2.2.1.1.differentiable (by simp) r).hasDerivAt
  · exact ((euler_smooth hm.1.1).differentiable (by simp) r).hasDerivAt
  · exact ((euler_smooth hm.2.1.1).differentiable (by simp) r).hasDerivAt
  · exact ((euler_smooth hm.2.2.1.1).differentiable (by simp) r).hasDerivAt

lemma state_ode (hm : SixMode n l κ c Y Ω W) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (state Y Ω W) (radial n l κ c r (state Y Ω W r)) r := by
  refine (state_deriv hm r).congr_deriv ?_
  apply (smul_right_inj (Complex.ofReal_ne_zero.mpr hr.1.ne')).mp
  rw [radial, smul_apply, smul_smul, show (r:ℂ) * (2*r) = 2*(r:ℂ)^2 by ring,
    matrix_mul n l κ c (sq_right hr.1), rows_iff]
  exact ⟨rfl, rfl, rfl, hm.2.2.2.2.2.2.1 r hr⟩

lemma radial_continuous (hn : 1 ≤ n) (l κ c : ℝ) (hr : 0 < r) :
    ContinuousAt (radial n l κ c) r :=
  (continuousAt_const.mul Complex.continuous_ofReal.continuousAt).smul
    ((matrix_analytic hn l κ c (sq_right hr)).continuousAt.comp (f := fun t : ℝ => (t:ℂ)^2)
      (Complex.continuous_ofReal.pow 2).continuousAt)

lemma trace_deriv {q : ℂ → SixState}
    (hq : ∀ x : ℂ, 0 < x.re → HasDerivAt q (matrix n l κ c x (q x)) x) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => q ((t:ℂ)^2)) (radial n l κ c r (q ((r:ℂ)^2))) r := by
  have ds : HasDerivAt (fun t : ℝ => (t:ℂ)^2) (2*(r:ℂ)) r := by
    simpa using (hasDerivAt_id' r).ofReal_comp.fun_pow 2
  exact (hq _ (sq_right hr)).scomp r ds

/-- The lower endpoint can be chosen below both the initial and target radii.
The derivative is only used in the interior, so this also gives the wall value. -/
lemma trace_eq {q : ℂ → SixState} (hn : 1 ≤ n) (hm : SixMode n l κ c Y Ω W)
    (hq : ∀ x : ℂ, 0 < x.re → HasDerivAt q (matrix n l κ c x (q x)) x)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hinit : q ((s:ℂ)^2) = state Y Ω W s)
    (hr : r ∈ Ioc (0:ℝ) 1) : q ((r:ℂ)^2) = state Y Ω W r := by
  obtain ⟨a, ha, hat⟩ := exists_between (lt_min hs.1 hr.1)
  have hs' : s ∈ Ioo a 1 := ⟨hat.trans_le (min_le_left _ _), hs.2⟩
  have hr' : r ∈ Icc a 1 := ⟨hat.le.trans (min_le_right _ _), hr.2⟩
  have hc : ContinuousOn (radial n l κ c) (Icc a 1) :=
    fun _ ht => (radial_continuous hn l κ c (ha.trans_le ht.1)).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc.nnnorm
  have hL : ∀ t ∈ Ioo a 1, LipschitzOnWith K (radial n l κ c t) univ := by
    intro t ht
    exact ((radial n l κ c t).lipschitz.weaken
      (hK (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc
    (v := fun t => radial n l κ c t) (s := fun _ => univ)
    (f := fun t => q ((t:ℂ)^2)) (g := state Y Ω W) hL hs'
    (fun t ht => (trace_deriv hq (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => trace_deriv hq (ha.trans ht.1)) (fun _ _ => mem_univ _)
    (fun t _ => (state_deriv hm t).continuousAt.continuousWithinAt)
    (fun t ht => state_ode hm ⟨ha.trans ht.1, ht.2⟩) (fun _ _ => mem_univ _) hinit hr'

end Pipeflow.GlobalSix
