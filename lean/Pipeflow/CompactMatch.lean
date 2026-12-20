/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContinuedSix

/-! # Compact-parameter matching at the paper's interior point -/
noncomputable section
namespace Pipeflow
open Set Filter
open scoped Topology

/-- Endpoints are the exact reals denoted by the binary64 input. -/
structure ParameterBox where
  order : ℕ
  kmin : ℝ
  kmax : ℝ
  Lmin : ℝ
  Lmax : ℝ
  cmin : ℝ
  cmax : ℝ

def ParameterBox.contains (b : ParameterBox) (n : ℕ) (κ L c : ℝ) : Prop :=
  n = b.order ∧ κ ∈ Icc b.kmin b.kmax ∧ L ∈ Icc b.Lmin b.Lmax ∧ c ∈ Icc b.cmin b.cmax

def matchPoint : ℂ := 1/2 + 3*Complex.I/16

def planeSolution (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) : Prop :=
  ∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v

/-- Traces at the matching point of solutions regular at the axis. -/
def regularPlane (n : ℕ) (l κ c : ℝ) : Set SixState :=
  {v | ∃ q, planeSolution n l κ c q ∧ q matchPoint = v ∧
    ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
      ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x}

/-- Traces at the same point of solutions with Y = W = θW = 0 on the wall. -/
def wallPlane (n : ℕ) (l κ c : ℝ) : Set SixState :=
  {v | ∃ q, planeSolution n l κ c q ∧ q matchPoint = v ∧
    q 1 0 = 0 ∧ q 1 2 = 0 ∧ q 1 5 = 0}

theorem matchTrace {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ} {q : ℂ → SixState}
    (hm : SixMode n l κ c Y Ω W) (hq : ContinuedSix n l κ c Y Ω W q) :
    q matchPoint ∈ regularPlane n l κ c ∩ wallPlane n l κ c ∧ q matchPoint ≠ 0 := by
  obtain ⟨_, _, _, hy, hw, hd, _, _⟩ := hm
  obtain ⟨_, _, hs, htr, hg⟩ := hq
  have hsol : planeSolution n l κ c q := fun x hx => (hs x hx).2
  have h1 := htr 1 (right_mem_Ioc.mpr zero_lt_one)
  rw [Complex.ofReal_one, one_pow] at h1
  refine ⟨⟨⟨q, hsol, rfl, hg⟩, ⟨q, hsol, rfl, ?_⟩⟩,
    (hs matchPoint (by norm_num [matchPoint, Complex.div_re, Complex.normSq_apply])).1⟩
  rw [h1]
  exact ⟨hy, hw, hd⟩

/-- Compare the continued traces on a covering box of Computations 6.1 and 6.2. -/
theorem compactMatch {boxes : Fin 37554 → ParameterBox}
    (hmatch : ∀ i (n : ℕ) (l κ c : ℝ), 0 ≤ l → (boxes i).contains n κ (l^2) c →
      ∀ v ∈ regularPlane n l κ c ∩ wallPlane n l κ c, v = 0)
    {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ} {q : ℂ → SixState}
    (hl : 0 < l) (hm : SixMode n l κ c Y Ω W) (hq : ContinuedSix n l κ c Y Ω W q)
    (hbox : ∃ i, (boxes i).contains n κ (l^2) c) : False := by
  obtain ⟨i, hi⟩ := hbox
  obtain ⟨hmem, hne⟩ := matchTrace hm hq
  exact hne (hmatch i n l κ c hl.le hi _ hmem)

#print axioms compactMatch
end Pipeflow
