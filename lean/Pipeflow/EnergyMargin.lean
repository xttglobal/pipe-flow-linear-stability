/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyCost
import Pipeflow.EnergyBarrier
import Pipeflow.RadialEnergy
import Pipeflow.Symmetry
import Pipeflow.EnergyMarginCrossing
import Pipeflow.EnergyMarginDet
import Mathlib.Tactic.IntervalCases

/-! # Energy margin for nonzero angular orders -/

namespace Pipeflow
open Set MeasureTheory EnergyMargin EnergyProof
open scoped InnerProductSpace

private theorem margin_endpoints {n : ℕ} (hn : 1 ≤ n) (hl : n ≤ 10) :
    0 ≤ endpoint n ∧ endpoint n ≤ 9 ∧ 82 ≤ dissipation (endpoint n) (n:ℤ) := by
  interval_cases n <;> norm_num [endpoint,dissipation,max_def]

private theorem margin_outside {R a : ℝ} {n : ℕ} {s : ℂ} (hR : 0 < R) (h81 : R ≤ 81)
    (he : RadialEigen R a (n:ℤ) s) (h : 82 ≤ dissipation a (n:ℤ)) : s.re < 0 := by
  exact lt_of_le_of_lt (radialRange hR he).1
    (sub_neg.mpr ((one_lt_div hR).mpr (by linarith only [h81,h])))

/-- The determinant and summability tests exclude a crossing of the energy level up to Reynolds number 81. -/
theorem energyMargin
    (hregular : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s → RadialEigen R a n s)
    (hcheck : ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∀ a t : ℝ,
      ((a = 0 ∧ t ∈ Icc (-1/2000:ℝ) (1-578/100/81)) ∨
        (a ∈ Icc (0:ℝ) (endpoint n) ∧ t = -1/2000)) →
      (wall n a t).det ≠ 0 ∧ ∀ j, Summable (fun k => (unitRow n a t j k).a) ∧
        Summable (fun k => (unitRow n a t j k).next) ∧
        Summable (fun k => (unitRow n a t j k).c) ∧
        Summable (fun k => (unitRow n a t j k).d))
    (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
      ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
    (hreg : ∀ (a t : ℝ) (n : ℤ) (y : Graph.domain n), Graph.vel y ≠ 0 →
      (∀ᵐ x ∂discMeasure,
      let u := Graph.vel y
      let W := (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x
      let F : Fin 3 → ℂ := ![(x 0 : ℂ)*u 2 x, (x 1 : ℂ)*u 2 x, W]
      let G : Fin 3 → ℂ := ![Graph.dp y 0 x, Graph.dp y 1 x, Complex.I * a * Graph.prs y x]
      Graph.du y 0 0 x + Graph.du y 1 1 x + Complex.I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, (t:ℂ) * u j x - F j + G j =
        (Graph.ddu y 0 0 j x + Graph.ddu y 1 1 j x - (a : ℂ)^2 * u j x) / 81) →
    EnergyEigen a n t)
    (hc : ∀ n, IsCompactOperator (Graph.low n))
    (hb : ∀ n, ∀ y : Graph.target n, ∃! x : Graph.domain n, Graph.principal n x = y) :
    ∀ R : ℝ, 0 < R → R ≤ 81 → ∀ a n s, n ≠ 0 → Eigen R a n s → s.re < 0 := by
  intro R hR h81 a j s hj he
  obtain ⟨z,hz,hre⟩ := eigenSymmetry (hregular R hR a j s he)
  let n := j.natAbs
  have hn : 1 ≤ n := by unfold n; omega
  by_cases hl : n ≤ 10
  · obtain ⟨h0,h9,h82⟩ := margin_endpoints hn hl
    by_cases ha : |a| ≤ endpoint n
    · refine cost_stable ibp (T := shift) hR h81 (barrier ibp hreg hj (hc j) (hb j) a ?_) he
      intro b hb t ht htest hen
      have h := hcheck n hn hl b t
      obtain ⟨hdet,hser⟩ := h (htest.imp
        (fun hz => ⟨hz,ht,(EnergyMargin.balance hen).1⟩)
        (fun ht' => ⟨⟨hb.1,hb.2.trans ha⟩,ht'⟩))
      exact hdet (determinant hn hser hen)
    · rw [← hre]
      apply margin_outside hR h81 hz
      exact h82.trans (add_le_add_left (pow_le_pow_left₀ h0 (le_of_not_ge ha) 2) _)
  · rw [← hre]
    apply margin_outside hR h81 hz
    have hm : (11:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 11 ≤ n)
    change 82 ≤ dissipation |a| (n:ℤ)
    rw [dissipation,Int.natAbs_natCast]
    refine le_add_of_nonneg_of_le (sq_nonneg _) (le_max_of_le_right ?_)
    nlinarith only [hm]

#print axioms energyMargin

end Pipeflow
