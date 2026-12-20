/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyFlux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Pipeflow
open Set

namespace DiscBarrier

/-- The degree-five truncation in `r²` with coefficients `(-289/200)^k / (k!)²`,
scaled by `200^5 * (5!)²` to clear denominators. -/
private def discProfile (r : ℝ) : ℝ :=
  4608000000000000 - 6658560000000000 * r ^ 2 + 2405404800000000 * r ^ 4 -
    386201104000000 * r ^ 6 + 34878787205000 * r ^ 8 - 2015993900449 * r ^ 10

/-- The radial flux `r * discProfile' r`. -/
private def flux (r : ℝ) : ℝ :=
  -13317120000000000 * r ^ 2 + 9621619200000000 * r ^ 4 -
    2317206624000000 * r ^ 6 + 279030297640000 * r ^ 8 - 20159939004490 * r ^ 10

private lemma profile_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < discProfile r := by
  have ht : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2)
  have h : discProfile r = 1506489304551 + 2876918532682245 * (1 - r ^ 2) +
      1435914272225510 * (1 - r ^ 2) ^ 2 + 266845894184490 * (1 - r ^ 2) ^ 3 +
      24798817702755 * (1 - r ^ 2) ^ 4 + 2015993900449 * (1 - r ^ 2) ^ 5 := by
    unfold discProfile
    ring
  rw [h]
  positivity

private lemma profile_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt discProfile (flux r / r) r := by
  have h₂ := ((hasDerivAt_pow 2 r).const_mul 6658560000000000).const_sub 4608000000000000
  have h₄ := h₂.fun_add ((hasDerivAt_pow 4 r).const_mul 2405404800000000)
  have h₆ := h₄.fun_sub ((hasDerivAt_pow 6 r).const_mul 386201104000000)
  have h₈ := h₆.fun_add ((hasDerivAt_pow 8 r).const_mul 34878787205000)
  have h := h₈.fun_sub ((hasDerivAt_pow 10 r).const_mul 2015993900449)
  refine h.congr_deriv ((eq_div_iff hr.ne').mpr ?_)
  unfold flux
  norm_num
  ring

/-- All terms except the last cancel in the radial equation. -/
private lemma flux_deriv (r : ℝ) :
    HasDerivAt flux (-(578 / 100) * r * discProfile r - 1165244474459522 / 100 * r ^ 11) r := by
  have h₂ := (hasDerivAt_pow 2 r).const_mul (-13317120000000000)
  have h₄ := h₂.fun_add ((hasDerivAt_pow 4 r).const_mul 9621619200000000)
  have h₆ := h₄.fun_sub ((hasDerivAt_pow 6 r).const_mul 2317206624000000)
  have h₈ := h₆.fun_add ((hasDerivAt_pow 8 r).const_mul 279030297640000)
  have h := h₈.fun_sub ((hasDerivAt_pow 10 r).const_mul 20159939004490)
  refine h.congr_deriv ?_
  unfold discProfile
  norm_num
  ring

private lemma quotient_bound {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (q : ℝ) :
    ((-(578 / 100) * r * p - 1165244474459522 / 100 * r ^ 11) * p - q * (q / r)) / p ^ 2 +
      (q / p) ^ 2 / r ≤ -(578 / 100) * r := by
  calc
    _ = -(578 / 100) * r - 1165244474459522 / 100 * r ^ 11 / p := by
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

end DiscBarrier

open DiscBarrier in
/-- A logarithmic derivative barrier for the radial disc energy. -/
theorem discBarrier : ∃ B : ℝ → ℝ, DiscBarrier B := by
  refine ⟨fun r => flux r / discProfile r, ?_, ?_, ?_⟩
  · refine ContinuousOn.div ?_ ?_ (fun r hr => (profile_pos hr).ne')
    · unfold flux
      fun_prop
    · unfold discProfile
      fun_prop
  · simp [flux]
  · intro r hr
    have hp := profile_pos (Ioo_subset_Icc_self hr)
    have h := (flux_deriv r).fun_div (profile_deriv hr.1) hp.ne'
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]
    exact quotient_bound hr.1 hp (flux r)

end Pipeflow
