/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxisExtract
import Pipeflow.AxisElim
import Pipeflow.AxisNonzero
import Pipeflow.ZeroFlux
import Pipeflow.ZeroExclusion
import Pipeflow.ComparisonExistence

namespace Pipeflow

/-- The terminal inequalities of Computation 3.1 exclude a neutral axisymmetric mode. -/
theorem axisExclusion
    (hsign : ∀ y b w σ lam : ℝ, 0 < y → y ≤ 5/8 → 0 ≤ b → b ≤ 15 →
      0 ≤ w → w ≤ 1 → (σ = 1 ∨ σ = -1) → 0 ≤ lam → lam ≤ 56 →
      (y = 5/8 ∨ lam = 56) → ∀ A B C D,
      EndColumn y b w σ lam 1 0 A → EndColumn y b w σ lam 0 1 B →
      EndColumn y b w σ 0 1 0 C → EndColumn y b w σ 0 0 1 D →
      ProductSigns (endAllowance y) A B C D)
    (R l c : ℝ) (hR : 0 < R) (hl : 0 < l) (hk : l^3 ≤ l*R) :
    ¬ RadialEigen R l 0 (-Complex.I * l * c) := by
  intro he
  obtain ⟨f, h, P, hs, hne⟩ := axisExtract hR hl he
  obtain ⟨hw, hforce⟩ := axisNonzero hs hne
  have hΩ := zeroFlux (radialOp_smooth hs.1 (l^2)) (axisElim hs) hforce
  obtain ⟨J, q, hj⟩ := comparisonExists (l^2) (sq_nonneg l)
  obtain ⟨hf, hz, _, _, hd⟩ := radialFluxLaws hs.1 (l^2)
  have hwall : radialLift f 1 = 0 := by simp [radialLift, hs.2.2.2.1]
  exact zeroNonzero hsign (mul_pos hl hR) hl.le hk hΩ hj
    (zeroOrthogonal hj hΩ.1 hf.continuousOn hz.continuousOn hwall hw hd)

end Pipeflow
