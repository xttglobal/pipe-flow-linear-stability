/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContinuedSix
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

/-! # The coefficient operator in the variable x = r² -/
noncomputable section
namespace Pipeflow.GlobalSix

open Set Filter
open scoped Topology

/-- The rows of the equation for the Euler derivative. -/
def rows (n : ℕ) (l κ c : ℝ) (x : ℂ) : Fin 6 → SixState →L[ℂ] ℂ :=
  let p : Fin 6 → SixState →L[ℂ] ℂ := fun i => ContinuousLinearMap.proj i
  let N := waveN n l x
  let m := x * waveV κ c x
  let M := N + m
  let a := x * waveA n l x
  let γ := (n:ℂ)^2 / N
  let β := 2*a*γ
  let b := 4*Complex.I*κ*x*γ
  ![p 3, p 4, p 5,
    M • p 0 - a • p 3 + β • p 1 - b • p 2,
    (M-β) • p 1 - m • p 0 + (2*a) • p 3 + a • p 4 + (2*b) • p 2,
    N • p 2 + a • p 5 + x • p 1]

/-- The matrix as an endomorphism of the coordinate space. -/
def matrix (n : ℕ) (l κ c : ℝ) (x : ℂ) : SixState →L[ℂ] SixState :=
  (2*x)⁻¹ • ContinuousLinearMap.pi (rows n l κ c x)

variable {n : ℕ} {l κ c : ℝ} {x : ℂ}

lemma waveN_right (hn : 1 ≤ n) (l : ℝ) (hx : 0 < x.re) : waveN n l x ≠ 0 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h : 0 < (waveN n l x).re := by
    rw [waveN, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  exact fun he => by simp [he] at h

lemma rows_analytic (hn : 1 ≤ n) (l κ c : ℝ) (hx : 0 < x.re) :
    AnalyticAt ℂ (rows n l κ c) x := by
  have hN : AnalyticAt ℂ (waveN n l) x := by unfold waveN; fun_prop
  have hV : AnalyticAt ℂ (waveV κ c) x := by unfold waveV; fun_prop
  have hA : AnalyticAt ℂ (waveA n l) x :=
    analyticAt_const.div hN (waveN_right hn l hx)
  have hγ : AnalyticAt ℂ (fun z => (n:ℂ)^2 / waveN n l z) x :=
    analyticAt_const.div hN (waveN_right hn l hx)
  refine AnalyticAt.pi (f := fun i z => rows n l κ c z i) ?_
  intro i
  fin_cases i <;> simp [rows] <;> fun_prop (disch := exact waveN_right hn l hx)

lemma matrix_analytic (hn : 1 ≤ n) (l κ c : ℝ) (hx : 0 < x.re) :
    AnalyticAt ℂ (matrix n l κ c) x := by
  have h : x ≠ 0 := fun he => by simp [he] at hx
  have hi : AnalyticAt ℂ (fun z => (2*z)⁻¹) x := by
    fun_prop (disch := exact mul_ne_zero two_ne_zero h)
  let P := ContinuousLinearMap.piEquivL ℂ SixState (fun _ : Fin 6 => ℂ)
  exact hi.smul ((P.toContinuousLinearMap.analyticAt _).comp (rows_analytic hn l κ c hx))

lemma matrix_mul (n : ℕ) (l κ c : ℝ) (hx : 0 < x.re) (u : SixState) :
    (2*x) • matrix n l κ c x u = ContinuousLinearMap.pi (rows n l κ c x) u := by
  have h : x ≠ 0 := fun he => by simp [he] at hx
  rw [matrix, smul_apply, smul_inv_smul₀ (mul_ne_zero two_ne_zero h)]

lemma rows_iff (n : ℕ) (l κ c : ℝ) (x : ℂ) (u v : SixState) :
    v = ContinuousLinearMap.pi (rows n l κ c x) u ↔
    v 0 = u 3 ∧ v 1 = u 4 ∧ v 2 = u 5 ∧
    SixRows n l κ c x (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 3) (v 4) (v 5) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

lemma matrix_sixAt (n : ℕ) (l κ c : ℝ) (hx : 0 < x.re) (u : SixState) :
    SixAt n l κ c x u (matrix n l κ c x u) :=
  (rows_iff n l κ c x u _).mp (matrix_mul n l κ c hx u)

end Pipeflow.GlobalSix
