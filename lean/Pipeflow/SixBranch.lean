/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SingularUniqueness
import Pipeflow.SixResidue

/-! # Matching the smooth and holomorphic branches at zero -/
noncomputable section
namespace Pipeflow.GlobalSix
open Set Filter
open scoped Topology ContDiff

def realCoeff (n : ℕ) (l κ c r : ℝ) : SixState →L[ℝ] SixState :=
  ((2:ℂ) • coeff n l κ c ((r:ℂ)^2)).restrictScalars ℝ

variable {n : ℕ} {l κ c : ℝ} {Y Ω W : ℝ → ℂ}

lemma realCoeff_flat (hn : 1 ≤ n) (l κ c : ℝ) :
    HasDerivAt (realCoeff n l κ c) 0 0 := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_pow 2
  have hh := (coeff_analytic hn l κ c).differentiableAt.hasDerivAt.scomp_of_eq
    (0:ℝ) h (by simp)
  have hh' : HasDerivAt (fun t : ℝ => (2:ℂ) • coeff n l κ c ((t:ℂ)^2)) 0 0 := by
    refine (hh.const_smul (2:ℂ)).congr_deriv ?_
    ext1 v
    simp only [smul_apply, ContinuousLinearMap.zero_apply, zero_smul, smul_zero]
  let L := ContinuousLinearMap.restrictScalarsL ℂ SixState SixState ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hh').congr_deriv (map_zero L)

lemma realCoeff_square (n : ℕ) (l κ c : ℝ) (v : SixState) :
    realCoeff n l κ c 0 (realCoeff n l κ c 0 v) =
      -((2*n:ℕ):ℝ) • realCoeff n l κ c 0 v := by
  change (2:ℂ) • coeff n l κ c ((0:ℂ)^2) ((2:ℂ) • coeff n l κ c ((0:ℂ)^2) v) =
    -((2*n:ℕ):ℝ) • ((2:ℂ) • coeff n l κ c ((0:ℂ)^2) v)
  rw [← Complex.coe_smul, map_smul, zero_pow (by decide : 2 ≠ 0), coeff_square]
  push_cast
  module

lemma initial {g : ℝ → SixState} (hn : 1 ≤ n) (hg : ContDiff ℝ ∞ g)
    (he : ∀ r ∈ Ioo (0:ℝ) 1, r • deriv g r = realCoeff n l κ c r (g r)) :
    coeff n l κ c 0 (g 0) = 0 := by
  have hd : ContinuousAt (fun t => t • deriv g t) (0:ℝ) :=
    continuousAt_id.smul (contDiff_infty_iff_deriv.mp hg).2.continuous.continuousAt
  have ha : ContinuousAt (fun t => realCoeff n l κ c t (g t)) 0 :=
    (realCoeff_flat hn l κ c).continuousAt.clm_apply hg.continuous.continuousAt
  have heq : (fun t => t • deriv g t) =ᶠ[𝓝[>] (0:ℝ)] fun t => realCoeff n l κ c t (g t) :=
    eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he
  have h0 := tendsto_nhds_unique_of_eventuallyEq (hd.tendsto.mono_left nhdsWithin_le_nhds)
    (ha.tendsto.mono_left nhdsWithin_le_nhds) heq
  apply (smul_right_inj (two_ne_zero : (2:ℂ) ≠ 0)).mp
  rw [smul_zero]
  change (0:ℝ) • deriv g 0 = (2:ℂ) • coeff n l κ c ((0:ℂ)^2) (g 0) at h0
  rw [zero_smul, zero_pow (by decide : 2 ≠ 0)] at h0
  exact h0.symm

theorem agree (hn : 1 ≤ n) {u : ℝ → SixState} (hu : ContinuousAt u 0) (hz : u 0 = 0)
    (hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ du, HasDerivAt u du r ∧
      r • du = realCoeff n l κ c r (u r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), u r = 0 := by
  have hf := realCoeff_flat hn l κ c
  refine Singular.unique (show 2 ≤ 2*n by omega) (realCoeff_square n l κ c)
    (continuousAt_dslope_same.mpr hf.differentiableAt)
    (by rw [dslope_same, hf.deriv]) hu hz ?_
  filter_upwards [hd] with r hr
  obtain ⟨du, hdu, heq⟩ := hr
  refine ⟨du, hdu, ?_⟩
  have he := sub_smul_dslope (realCoeff n l κ c) 0 r
  rw [sub_zero] at he
  rw [heq, ← smul_apply, he, sub_apply, add_sub_cancel]

end Pipeflow.GlobalSix
