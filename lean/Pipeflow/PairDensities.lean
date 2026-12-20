/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveMoment
import Mathlib.Analysis.Calculus.Deriv.Inv
import Pipeflow.WaveBoundary
import Pipeflow.WaveOrder
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The radial Dirichlet quotient and the five densities for the pairings

All densities here refer to dr/r. In particular radMass integrates against r dr. -/
noncomputable section
namespace Pipeflow
open Set

noncomputable def speedDistance (c : ℝ) : ℝ := max 0 (max (-c) (c-1))

def radialN (n : ℕ) (l r : ℝ) := (n:ℝ)^2 + l^2*r^2
def radMass (f : ℝ → ℂ) (r : ℝ) := r^2 * ‖f r‖^2
def radDir (n : ℕ) (f : ℝ → ℂ) (r : ℝ) := ‖euler f r‖^2 + (n:ℝ)^2 * ‖f r‖^2
def wEnergy (n : ℕ) (l : ℝ) (W : ℝ → ℂ) (r : ℝ) :=
  ‖euler W r‖^2 / radialN n l r + ‖W r‖^2
def weighted (n : ℕ) (l : ℝ) (f : ℝ → ℂ) (r : ℝ) :=
  radMass f r / radialN n l r
def yEnergy (n : ℕ) (l : ℝ) (Y : ℝ → ℂ) (r : ℝ) :=
  ‖euler Y r‖^2 + radialN n l r * ‖Y r‖^2

/-- Variational definition of the squared first Dirichlet frequency in order n. -/
def dirichletSq (n : ℕ) := sInf {j : ℝ | ∃ (f : ℝ → ℂ) (m h : ℝ),
  RegularOrder n f ∧ f 1 = 0 ∧ Moment (radMass f) m ∧ Moment (radDir n f) h ∧
  0 < m ∧ j = h/m}

variable {n : ℕ} {l r : ℝ} {f : ℝ → ℂ}

lemma radialN_pos (hn : 1 ≤ n) (l r : ℝ) : 0 < radialN n l r := waveN_pos hn l r

lemma radMass_nn (f : ℝ → ℂ) (r : ℝ) : 0 ≤ radMass f r :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma radDir_nn (n : ℕ) (f : ℝ → ℂ) (r : ℝ) : 0 ≤ radDir n f r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma weighted_nn (hn : 1 ≤ n) (l : ℝ) (f : ℝ → ℂ) (r : ℝ) : 0 ≤ weighted n l f r :=
  div_nonneg (radMass_nn _ _) (radialN_pos hn l r).le

lemma wEnergy_nn (hn : 1 ≤ n) (l : ℝ) (f : ℝ → ℂ) (r : ℝ) : 0 ≤ wEnergy n l f r :=
  add_nonneg (div_nonneg (sq_nonneg _) (radialN_pos hn l r).le) (sq_nonneg _)

lemma yEnergy_nn (hn : 1 ≤ n) (l : ℝ) (f : ℝ → ℂ) (r : ℝ) : 0 ≤ yEnergy n l f r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (radialN_pos hn l r).le (sq_nonneg _))

private lemma RegularOrder.dnorm (hf : RegularOrder n f) :
    Differentiable ℝ fun r => ‖f r‖^2 := Differentiable.norm_sq (𝕜 := ℂ) (contDiff_infty_iff_deriv.mp hf.1).1

private lemma radialN_diff (n : ℕ) (l : ℝ) : Differentiable ℝ (radialN n l) :=
  differentiable_const _ |>.add ((differentiable_const _).mul (differentiable_id.pow 2))

private lemma momentDiff {g : ℝ → ℝ} (hd : Differentiable ℝ g) (hz : g 0 = 0) :
    ∃ a, Moment g a := Moment.exists_of_zero hd.continuous (hd 0) hz

lemma RegularOrder.mass (hf : RegularOrder n f) : ∃ m, Moment (radMass f) m := by
  exact momentDiff ((differentiable_id.pow 2).mul hf.dnorm) (by simp [radMass])

lemma RegularOrder.dir (hf : RegularOrder n f) (hn : 1 ≤ n) :
    ∃ h, Moment (radDir n f) h := by
  refine momentDiff (hf.euler.dnorm.add ((differentiable_const _).mul hf.dnorm)) ?_
  simp [radDir, wEnergy, yEnergy, hf.euler.zero hn, hf.zero hn]

lemma RegularOrder.we (hf : RegularOrder n f) (hn : 1 ≤ n) (l : ℝ) :
    ∃ e, Moment (wEnergy n l f) e := by
  refine momentDiff ((hf.euler.dnorm.div (radialN_diff n l)
    (fun r => (radialN_pos hn l r).ne')).add hf.dnorm) ?_
  simp [radDir, wEnergy, yEnergy, hf.euler.zero hn, hf.zero hn]

lemma RegularOrder.wt (hf : RegularOrder n f) (hn : 1 ≤ n) (l : ℝ) :
    ∃ t, Moment (weighted n l f) t := by
  refine momentDiff (((differentiable_id.pow 2).mul hf.dnorm).div (radialN_diff n l)
    (fun r => (radialN_pos hn l r).ne')) ?_
  simp [weighted, radMass]

lemma RegularOrder.ye (hf : RegularOrder n f) (hn : 1 ≤ n) (l : ℝ) :
    ∃ h, Moment (yEnergy n l f) h := by
  refine momentDiff (hf.euler.dnorm.add ((radialN_diff n l).mul hf.dnorm)) ?_
  simp [radDir, wEnergy, yEnergy, hf.euler.zero hn, hf.zero hn]

lemma dirichlet_le {m h : ℝ} (hf : RegularOrder n f) (hf1 : f 1 = 0)
    (hm : Moment (radMass f) m) (hh : Moment (radDir n f) h) (hp : 0 ≤ m) :
    dirichletSq n*m ≤ h := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [mul_zero]
    exact hh.nonneg fun r _ => radDir_nn n f r
  unfold dirichletSq
  refine (le_div_iff₀ hp).mp (csInf_le ?_ ⟨f, m, h, hf, hf1, hm, hh, hp, rfl⟩)
  refine ⟨0, ?_⟩
  rintro j ⟨g, a, b, _, _, _, hb, ha, rfl⟩
  exact div_nonneg (hb.nonneg fun r _ => radDir_nn n g r) ha.le

lemma massLower {m h : ℝ} (hn : 1 ≤ n) (hf : RegularOrder n f) (hf1 : f 1 = 0)
    (hm : Moment (radMass f) m) (hh : Moment (yEnergy n l f) h) :
    (dirichletSq n + l^2)*m ≤ h ∧ ((n:ℝ)^2+l^2)*m ≤ h := by
  obtain ⟨j, hj⟩ := hf.dir hn
  have hd := dirichlet_le hf hf1 hm hj (hm.nonneg fun r _ => radMass_nn f r)
  have he : j + l^2*m ≤ h := by
    refine (hj.add (hm.mul (l^2))).mono hh fun r _ => le_of_eq ?_
    dsimp [radMass, radDir, yEnergy, radialN]
    ring
  have hc : (n:ℝ)^2*m ≤ j := by
    refine (hm.mul ((n:ℝ)^2)).mono hj fun r hr => ?_
    have h := pow_le_one₀ hr.1.le hr.2.le (n := 2)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg ‖f r‖) h)
      (sq_nonneg (n:ℝ))).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [add_mul, add_mul]
  exact ⟨(add_le_add_left hd _).trans he, (add_le_add_left hc _).trans he⟩

#print axioms massLower
end Pipeflow
