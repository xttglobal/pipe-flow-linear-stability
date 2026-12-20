/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # Product rules for the contour coordinates -/

namespace Pipeflow

/-- After substitution of the two derivative rows, the coefficients of
`A` and `B` cancel using `M * ρ = m` and `C * M = x`. -/
private theorem contourTRow {x m M ρ C : ℂ} (eρ : M * ρ = m) (eC : C * M = x)
    (N a R S j dρ P Q D E A B A₁ B₁ W W₁ : ℂ) :
    N*W + a*W₁ + x*(B+S*W) - C*(2-j)*(B₁+ρ*A₁) -
      C*((M*B-m*A+2*a*A₁+a*B₁+Q*B+(Q*S-N*S)*W+E*W₁) + dρ*A₁ +
        ρ*(M*A-a*A₁+P*B+(P*S-N*R)*W+D*W₁)) =
      (N+x*S+C*(N*(S+ρ*R)-(Q+ρ*P)*S))*W+(a-C*(E+ρ*D))*W₁
      -C*(Q+ρ*P)*B-C*((2-j+a)*B₁+((2-j)*ρ+dρ+a*(2-ρ))*A₁) := by
  linear_combination -B * eC - C * A * eρ

/-- The six contour rows. The identities hold even without the mode relation `M = N + m`. -/
theorem contourRows {x N m M a β b ρ R S C j dρ dR dS : ℂ}
    (eM : M = N + m) (eρ : M * ρ = m) (eR : M * R = b)
    (eS : M * S - m * R + 2 * b = 0) (eC : C * M = x)
    (Y Ω W Y₁ Ω₁ W₁ : ℂ) :
    let Y₂ := M*Y - a*Y₁ + β*Ω - b*W
    let Ω₂ := (M-β)*Ω - m*Y + 2*a*Y₁ + a*Ω₁ + 2*b*W
    let W₂ := N*W + a*W₁ + x*Ω
    let A := Y-R*W
    let B := Ω-S*W
    let A₁ := Y₁-R*W₁
    let B₁ := Ω₁-S*W₁
    let T := W₁-C*(B₁+ρ*A₁)
    let dA := Y₁-dR*W-R*W₁
    let dB := Ω₁-dS*W-S*W₁
    let dA₁ := Y₂-dR*W₁-R*W₂
    let dB₁ := Ω₂-dS*W₁-S*W₂
    let P := β-x*R
    let Q := -β-x*S
    let D := -2*a*R-dR
    let E := 2*a*R-dS
    dA = A₁-dR*W ∧ dB = B₁-dS*W ∧
    dA₁ = M*A-a*A₁+P*B+(P*S-N*R)*W+D*W₁ ∧
    dB₁ = M*B-m*A+2*a*A₁+a*B₁+Q*B+(Q*S-N*S)*W+E*W₁ ∧
    W₁-C*(2-j)*(B+ρ*A)-C*(dB+dρ*A+ρ*dA) =
      T+C*(dS+ρ*dR)*W-C*((2-j)*B+((2-j)*ρ+dρ)*A) ∧
    W₂-C*(2-j)*(B₁+ρ*A₁)-C*(dB₁+dρ*A₁+ρ*dA₁) =
      (N+x*S+C*(N*(S+ρ*R)-(Q+ρ*P)*S))*W+(a-C*(E+ρ*D))*W₁
      -C*(Q+ρ*P)*B-C*((2-j+a)*B₁+((2-j)*ρ+dρ+a*(2-ρ))*A₁) := by
  intro Y₂ Ω₂ W₂ A B A₁ B₁ T dA dB dA₁ dB₁ P Q D E
  have hA : dA = A₁-dR*W := by unfold dA A₁; ring
  have hB : dB = B₁-dS*W := by unfold dB B₁; ring
  have hA₁ : dA₁ = M*A-a*A₁+P*B+(P*S-N*R)*W+D*W₁ := by
    unfold dA₁ Y₂ W₂ A A₁ B P D
    linear_combination W * eR
  have hB₁ : dB₁ = M*B-m*A+2*a*A₁+a*B₁+Q*B+(Q*S-N*S)*W+E*W₁ := by
    unfold dB₁ Ω₂ W₂ B A A₁ B₁ Q E
    linear_combination W * eS
  refine ⟨hA, hB, hA₁, hB₁, ?_, ?_⟩
  · rw [hA, hB]
    unfold T
    ring
  · have hW₂ : W₂ = N*W + a*W₁ + x*(B+S*W) := by unfold W₂ B; ring
    rw [hW₂, hA₁, hB₁]
    rw [eM] at eρ eC ⊢
    exact contourTRow eρ eC N a R S j dρ P Q D E A B A₁ B₁ W W₁

end Pipeflow
