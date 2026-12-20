/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.GlobalSixGerm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! # Global continuation of the six-component system -/
noncomputable section
namespace Pipeflow

open Set Filter GlobalSix
open scoped Topology

/-- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
Theorem 4.7, supplies the general complex linear initial value theorem
`hTeschl`. Matrices act as linear operators on the coordinate space and
uniqueness is equality on the domain. The hypothesis `hg` supplies the
regular radial germ at the axis. -/
theorem globalSix
    (hTeschl : ∀ d : ℕ, 1 ≤ d → ∀ D : Set ℂ, IsOpen D → IsSimplyConnected D →
      ∀ (A : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (b : ℂ → Fin d → ℂ),
      AnalyticOnNhd ℂ A D → AnalyticOnNhd ℂ b D →
      ∀ z₀ ∈ D, ∀ u₀ : Fin d → ℂ, ∃ w : ℂ → Fin d → ℂ,
        w z₀ = u₀ ∧ (∀ z ∈ D, HasDerivAt w (A z (w z) + b z) z) ∧
        ∀ v : ℂ → Fin d → ℂ, v z₀ = u₀ →
          (∀ z ∈ D, HasDerivAt v (A z (v z) + b z) z) → EqOn v w D)
    {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}
    (hn : 1 ≤ n) (_hl : 0 < l) (_hk : 0 < κ) (hm : SixMode n l κ c Y Ω W)
    (hg : ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ![Y r, Ω r, W r, euler Y r, euler Ω r, euler W r] =
        (r:ℂ)^n • F ((r:ℂ)^2)) :
    ∃ q, ContinuedSix n l κ c Y Ω W q := by
  let D := {x : ℂ | 0 < x.re}
  have hD : IsSimplyConnected D := by
    haveI : ContractibleSpace D :=
      (convex_halfSpace_re_gt 0).contractibleSpace ⟨1, by simp⟩
    exact SimplyConnectedSpace.ofContractible D
  have hA : AnalyticOnNhd ℂ (matrix n l κ c) D :=
    fun _ hz => matrix_analytic hn l κ c hz
  have solve := hTeschl 6 (by decide) D open_right hD (matrix n l κ c) (fun _ => 0) hA
    (fun _ _ => analyticAt_const)
  simp only [add_zero] at solve
  obtain ⟨s, hs, hne⟩ := hm.2.2.2.2.2.2.2
  have hstate : state Y Ω W s ≠ 0 := by
    intro he
    rcases hne with h | h
    · exact h (congrFun he 0)
    · exact h (congrFun he 2)
  have hsD : (s:ℂ)^2 ∈ D := sq_right hs.1
  obtain ⟨w, hw₀, hw, _⟩ := solve _ hsD (state Y Ω W s)
  have hnz : ∀ x ∈ D, w x ≠ 0 := by
    intro x hx hwx
    obtain ⟨p, _, _, hu⟩ := solve x hx 0
    have hzero : EqOn (fun _ => 0) p D := by
      refine hu _ rfl ?_
      intro z _
      rw [map_zero]
      exact hasDerivAt_const _ _
    exact hstate (hw₀.symm.trans (((hu w hwx hw) hsD).trans (hzero hsD).symm))
  let q : ℂ → SixState := fun x => if 0 < x.re then w x else 0
  have hzero : q 0 = 0 := by simp [q]
  have heq : EqOn q w D := fun x hx => if_pos hx
  have hq : ∀ x : ℂ, 0 < x.re → HasDerivAt q (matrix n l κ c x (q x)) x := by
    intro x hx
    rw [heq (show x ∈ D from hx)]
    exact (hw x hx).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (open_right.mem_nhds hx))
  have htrace : ∀ r ∈ Ioc (0:ℝ) 1, q ((r:ℂ)^2) = state Y Ω W r :=
    fun _ hr => trace_eq hn hm hq hs ((heq hsD).trans hw₀) hr
  obtain ⟨F, hF, hgF⟩ := hg
  have hdiff : DifferentiableOn ℂ q D :=
    fun x hx => (hq x hx).differentiableAt.differentiableWithinAt
  have haxis : ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x := by
    apply complex_germ hF hdiff
    filter_upwards [hgF, eventually_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with r hr hpos hlt
    exact (htrace r ⟨hpos, hlt.le⟩).trans hr
  refine ⟨q, hzero, axis_continuity hn hF hzero haxis, ?_, htrace, F, hF, haxis⟩
  intro x hx
  exact ⟨(heq (show x ∈ D from hx)).trans_ne (hnz x hx),
    _, hq x hx, matrix_sixAt n l κ c hx (q x)⟩

#print axioms globalSix

end Pipeflow
