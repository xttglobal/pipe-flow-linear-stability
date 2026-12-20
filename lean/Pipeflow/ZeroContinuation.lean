/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ZeroDefinitions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

namespace Pipeflow
open Set

/-- If Ω vanished on an initial open interval, both Ω and its flux would
vanish at an interior point. Grönwall then propagates the zero data on
any compact subinterval to the right, away from the singular axis. -/
theorem zeroContinuation {L κ c : ℝ} {Ω p : ℝ → ℂ}
    (hc : ContinuousOn Ω (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Ω (p x / x) x ∧
      HasDerivAt p (((1/(x:ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) * Ω x) / 4) x)
    (hne : ∃ x ∈ Ioo (0:ℝ) 1, Ω x ≠ 0) :
    ∀ d : ℝ, 0 < d → ∃ x ∈ Ioo 0 d, Ω x ≠ 0 := by
  obtain ⟨b, hb, hne⟩ := hne
  intro d hdpos
  by_contra h
  have hz : ∀ x ∈ Ioo 0 d, Ω x = 0 := fun x hx => by
    by_contra hne'
    exact h ⟨x, hx, hne'⟩
  obtain ⟨a, ha, ham⟩ := exists_between (lt_min hdpos hb.1)
  obtain ⟨had, hab⟩ := lt_min_iff.mp ham
  have hda : HasDerivAt Ω 0 a := by
    apply (hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha had] with x hx using hz x hx
  have hpa : p a = 0 := by
    have hq := (hd a ⟨ha, hab.trans hb.2⟩).1.unique hda
    exact (div_eq_zero_iff.mp hq).resolve_right (Complex.ofReal_ne_zero.mpr ha.ne')
  let A : ℝ → ℂ × ℂ := fun x =>
    (1 / (x : ℂ), (1 / (x : ℂ) + L + Complex.I * κ * (1-x-c : ℝ)) / 4)
  have hrec : ContinuousOn (fun x : ℝ => 1 / (x : ℂ)) (Icc a b) :=
    continuousOn_const.div Complex.continuous_ofReal.continuousOn fun x hx =>
      Complex.ofReal_ne_zero.mpr (ha.trans_le hx.1).ne'
  have hA : ContinuousOn A (Icc a b) := by
    have hlin : Continuous (fun x : ℝ => Complex.I * κ * (1-x-c : ℝ)) := by
      fun_prop
    exact hrec.prodMk (((hrec.add continuousOn_const).add hlin.continuousOn).div_const 4)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.2.le
  have hpair : (Ω b, p b) = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun x => (Ω x, p x)) (f' := fun x => A x * (p x, Ω x)) (K := K)
      ((hc.prodMk hp).mono hsub) ?_ ?_ ?_ b ⟨hab.le, le_rfl⟩
    · intro x hx
      obtain ⟨hΩ, hp'⟩ := hd x ⟨ha.trans_le hx.1, hx.2.trans hb.2⟩
      dsimp only [A, Prod.mk_mul_mk]
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
      exact (hΩ.prodMk hp').hasDerivWithinAt
    · exact Prod.ext (hz a ⟨ha, had⟩) hpa
    · intro x hx
      apply norm_mul_le_of_le (hK x (Ico_subset_Icc_self hx))
      exact (max_comm ‖p x‖ ‖Ω x‖).le
  exact hne (congrArg Prod.fst hpair)

end Pipeflow
