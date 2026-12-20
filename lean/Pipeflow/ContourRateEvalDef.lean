/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRates

/-! # Rate of the common quadratic form on the two contour segments -/

noncomputable section
namespace Pipeflow.Contour
open ComplexConjugate

/-- Directional rate of `evaluate` at fixed κ. Each row is paired with its
rate, including the changes of the fast prefactor and the slow coefficients. -/
def evalRate (κ f D p : ℝ) (o : ℂ) (e : ℝ) (ρ R C μ : ℂ) (u : SixState)
    (df dD dp : ℝ) (doff : ℂ) (de : ℝ) (dρ dR dC dμ : ℂ) (du : SixState) : ℝ :=
  let S := -R*(2-ρ)
  let dS := -dR*(2-ρ) + (-R)*(-dρ)
  let A := u 0 - R*u 2
  let dA := du 0 - (dR*u 2 + R*du 2)
  let B := u 1 - S*u 2
  let dB := du 1 - (dS*u 2 + S*du 2)
  let A₁ := u 3 - R*u 5
  let dA₁ := du 3 - (dR*u 5 + R*du 5)
  let B₁ := u 4 - S*u 5
  let dB₁ := du 4 - (dS*u 5 + S*du 5)
  let z := (u 2 - C*(B+ρ*A))*Real.sqrt κ
  let dz := (du 2 - (dC*(B+ρ*A) + C*(dB+(dρ*A+ρ*dA))))*Real.sqrt κ
  let w := (u 5 - C*(B₁+ρ*A₁))*Real.sqrt κ
  let dw := (du 5 - (dC*(B₁+ρ*A₁) + C*(dB₁+(dρ*A₁+ρ*dA₁))))*Real.sqrt κ
  let f₀ := A+A₁*μ
  let df₀ := dA+(dA₁*μ+A₁*dμ)
  let f₂ := A-A₁*μ
  let df₂ := dA-(dA₁*μ+A₁*dμ)
  let f₁ := B+B₁*μ-ρ*f₂/4
  let df₁ := dB+(dB₁*μ+B₁*dμ)-(dρ*f₂+ρ*df₂)/4
  let f₃ := B-B₁*μ-ρ*f₀/4
  let df₃ := dB-(dB₁*μ+B₁*dμ)-(dρ*f₀+ρ*df₀)/4
  let sqRate := fun x dx : ℂ => 2 * (dx * conj x).re
  let plus := 16*‖f₀‖^2+‖f₁‖^2
  let dplus := 16*sqRate f₀ df₀+sqRate f₁ df₁
  let minus := 16*‖f₂‖^2+‖f₃‖^2
  let dminus := 16*sqRate f₂ df₂+sqRate f₃ df₃
  let dcross := (conj dz*o + conj z*doff)*w + conj z*o*dw
  (dD*(plus-(1+9*f)*minus) + D*(dplus-(9*df*minus+(1+9*f)*dminus))) +
    ((dp*‖z‖^2+p*sqRate z dz) + 2*dcross.re + (de*‖w‖^2+e*sqRate w dw))

end Pipeflow.Contour
