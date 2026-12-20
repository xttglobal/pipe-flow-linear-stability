/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.GlobalSixTrace
import Pipeflow.WaveOrder
import Mathlib.Tactic.Module

/-! # Removing the integral radial order

The coefficient for the smooth factor in the coordinate x = r² has residue
with minimal polynomial dividing T(T+n). -/
noncomputable section
namespace Pipeflow.GlobalSix

open Set Filter
open scoped ContDiff Topology

def coeff (n : ℕ) (l κ c : ℝ) (x : ℂ) : SixState →L[ℂ] SixState :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.pi (rows n l κ c x) -
    (n:ℂ) • ContinuousLinearMap.id ℂ SixState)

variable {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}

theorem coeff_analytic (hn : 1 ≤ n) (l κ c : ℝ) : AnalyticAt ℂ (coeff n l κ c) 0 := by
  have hn0 : waveN n l 0 ≠ 0 := by simpa using waveN_ne hn l 0
  have hN : AnalyticAt ℂ (waveN n l) 0 := by unfold waveN; fun_prop
  have hV : AnalyticAt ℂ (waveV κ c) 0 := by unfold waveV; fun_prop
  have hA : AnalyticAt ℂ (waveA n l) 0 := analyticAt_const.div hN hn0
  have hγ : AnalyticAt ℂ (fun z => (n:ℂ)^2 / waveN n l z) 0 := analyticAt_const.div hN hn0
  have h : AnalyticAt ℂ (rows n l κ c) 0 := by
    refine AnalyticAt.pi (f := fun i z => rows n l κ c z i) ?_
    intro i
    fin_cases i <;> simp [rows] <;> fun_prop (disch := exact hn0)
  let P := ContinuousLinearMap.piEquivL ℂ SixState (fun _ : Fin 6 => ℂ)
  have hs : AnalyticAt ℂ (fun _ : ℂ => (2:ℂ)⁻¹) 0 := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ : ℂ => (n:ℂ) • ContinuousLinearMap.id ℂ SixState) 0 :=
    analyticAt_const
  exact hs.smul (((P.toContinuousLinearMap.analyticAt _).comp h).sub hi)

theorem coeff_square (n : ℕ) (l κ c : ℝ) (v : SixState) :
    coeff n l κ c 0 (coeff n l κ c 0 v) = -(n:ℂ) • coeff n l κ c 0 v := by
  let T := ContinuousLinearMap.pi (rows n l κ c 0)
  have hT : T (T v) = (n:ℂ)^2 • v := by
    funext i
    fin_cases i <;> simp [T, rows, waveN]
  change (2:ℂ)⁻¹ • (T ((2:ℂ)⁻¹ • (T v - (n:ℂ) • v)) -
    (n:ℂ) • ((2:ℂ)⁻¹ • (T v - (n:ℂ) • v))) = -(n:ℂ) • ((2:ℂ)⁻¹ • (T v - (n:ℂ) • v))
  rw [map_smul, map_sub, map_smul, hT]
  module

theorem factor (hm : SixMode n l κ c Y Ω W) :
    ∃ g : ℝ → SixState, ContDiff ℝ ∞ g ∧
      ∀ r ∈ Icc (0:ℝ) 1, state Y Ω W r = (r:ℂ)^n • g r := by
  obtain ⟨y, hy, ey⟩ := hm.1.2
  obtain ⟨o, ho, eo⟩ := hm.2.1.2
  obtain ⟨w, hw, ew⟩ := hm.2.2.1.2
  obtain ⟨dy, hdy, edy⟩ := hm.1.euler.2
  obtain ⟨do', hdo, edo⟩ := hm.2.1.euler.2
  obtain ⟨dw, hdw, edw⟩ := hm.2.2.1.euler.2
  refine ⟨fun r => ![y r, o r, w r, dy r, do' r, dw r], ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    exacts [hy, ho, hw, hdy, hdo, hdw]
  intro r hr
  funext i
  fin_cases i
  exacts [ey r hr, eo r hr, ew r hr, edy r hr, edo r hr, edw r hr]

lemma factor_eq {g : ℝ → SixState} (hm : SixMode n l κ c Y Ω W) (hg : ContDiff ℝ ∞ g)
    (h : ∀ r ∈ Icc (0:ℝ) 1, state Y Ω W r = (r:ℂ)^n • g r)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    r • deriv g r = (2:ℂ) • coeff n l κ c ((r:ℂ)^2) (g r) := by
  have he : state Y Ω W =ᶠ[𝓝 r] fun t => (t:ℂ)^n • g t :=
    eventually_of_mem (Icc_mem_nhds hr.1 hr.2) h
  have hd := (hasDerivAt_pow n (r:ℂ)).comp_ofReal.smul
    (hg.differentiable (by simp) r).hasDerivAt
  have eq := (state_deriv hm r).unique (hd.congr_of_eventuallyEq he)
  have ev : (r:ℂ) • velocity Y Ω W r =
      ContinuousLinearMap.pi (rows n l κ c ((r:ℂ)^2)) (state Y Ω W r) :=
    (rows_iff _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, hm.2.2.2.2.2.2.1 r hr⟩
  have hp : (r:ℂ) * ((n:ℂ)*r^(n-1)) = (n:ℂ)*r^n := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, pow_succ]; ring
  rw [eq, h _ (Ioo_subset_Icc_self hr), map_smul, smul_add, smul_smul, smul_smul, hp] at ev
  rw [coeff, smul_apply, smul_inv_smul₀ two_ne_zero, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, ← Complex.coe_smul]
  apply (smul_right_inj (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr.1.ne'))).mp
  rw [smul_sub, ← ev]
  module

end Pipeflow.GlobalSix
