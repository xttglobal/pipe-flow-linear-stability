/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveSystem
import Mathlib.Tactic.LinearCombination

/-! # Elimination of the pressure terms in the three second derivatives -/

namespace Pipeflow

theorem sixAlgebra {n : ℕ} {l κ c : ℝ} {x H Q Q₁ W W₁ W₂ Y Y₁ Y₂ Ω Ω₁ Ω₂ : ℂ}
    (hN : waveN n l x ≠ 0)
    (hY : Y = 2*H + waveA n l x*W₁)
    (hU : Ω+Y = waveV κ c x * W + Q₁)
    (hU₁ : Ω₁+Y₁ = waveV κ c x*W₁ + 2*Complex.I*κ*x*W + waveN n l x*Q)
    (hU₂ : Ω₂+Y₂ = waveV κ c x*W₂ + 4*Complex.I*κ*x*W +
      2*(l:ℂ)^2*x*Q + waveN n l x*Q₁)
    (hY₂ : Y₂ = 2*((waveN n l x + x*waveV κ c x)*H - 2*Complex.I*κ*x*W - (l:ℂ)^2*x*Q) +
      2*(l:ℂ)^2*W₁ + 2*(x*waveA n l x)*((n:ℂ)^2 / waveN n l x)*Ω + (x*waveA n l x)*Ω₁)
    (hW₂ : W₂ = waveN n l x*W + x*waveA n l x*W₁ + x*Ω) :
    SixRows n l κ c x Y Ω W Y₁ Ω₁ W₁ Y₂ Ω₂ W₂ := by
  let N := waveN n l x
  let A := waveA n l x
  let V := waveV κ c x
  let γ := (n:ℂ)^2 / N
  let b := 4*Complex.I*κ*x*γ
  have hA : N*A = 2*(l:ℂ)^2 := mul_div_cancel₀ _ hN
  have hγ : 2*γ = 2 - x*A := by
    apply mul_right_cancel₀ hN
    have hγN : γ*N = (n:ℂ)^2 := div_mul_cancel₀ _ hN
    have hdef : N = (n:ℂ)^2 + (l:ℂ)^2*x := rfl
    linear_combination 2*hγN + x*hA - 2*hdef
  -- Multiplying the first derivative of U by xA isolates the Q term in both rows.
  have hQ : x*A*(Ω₁+Y₁) = x*A*V*W₁ + 4*Complex.I*κ*x*W - b*W + 2*(l:ℂ)^2*x*Q := by
    dsimp only [b]
    linear_combination x*A*hU₁ + x*Q*hA + 2*Complex.I*κ*x*W*hγ
  have hrow : Y₂ = (N+x*V)*Y - x*A*Y₁ + 2*(x*A)*γ*Ω - b*W := by
    linear_combination hY₂ - (N+x*V)*hY + hQ - W₁*hA
  refine ⟨hrow, ?_, hW₂⟩
  -- Subtract the Y row from the equation for U = Ω + Y.
  linear_combination hU₂ + V*hW₂ - N*hU - hQ - hrow

end Pipeflow
