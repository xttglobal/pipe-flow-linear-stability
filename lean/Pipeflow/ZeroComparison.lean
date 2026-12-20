/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroMonotone
import Pipeflow.ZeroRescale

/-! # The comparison column has real logarithmic derivative -/
namespace Pipeflow
open Set ComplexConjugate

theorem comparisonCurrent {L : ℝ} {J q : ℝ → ℂ} (h : ZeroRadial L 0 0 J q)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (q x * conj (J x)).im = 0 := by
  let F := fun t => (q t * conj (J t)).im
  have hc : ContinuousOn F (Icc 0 1) := Complex.continuous_im.comp_continuousOn'
    (h.2.1.mul (Complex.continuous_conj.comp_continuousOn' h.1))
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := h.2.2.2.2.1 t ht
    simpa [F] using (zeroCurrent ht.1 h₁ h₂).2.2
  have hm : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc <;> rw [interior_Icc]
    · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hd t ht).deriv.ge
  have ha : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc <;> rw [interior_Icc]
    · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hd t ht).deriv.le
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hF : F x = F 0 := le_antisymm (ha h0 hx hx.1) (hm h0 hx hx.1)
  simpa [F, h.2.2.1] using hF

lemma rescaleComparison {l y : ℝ} {J q : ℝ → ℂ} (hy : 0 < y) (hcap : y ≤ 5/8)
    (h : ZeroRadial (l^2) 0 0 J q) (w σ : ℝ) :
    EndSystem y (l*y) w σ 0 (fun s => J (endX y s)) (fun s => (y:ℂ) * q (endX y s)) := by
  simpa [EndSystem, endLambda] using zeroRescale le_rfl hy hcap h

end Pipeflow
