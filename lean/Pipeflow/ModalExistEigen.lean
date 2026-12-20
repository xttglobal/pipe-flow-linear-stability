/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistStokes
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex

theorem unpack_jet {f g h l : DiscScalar} (hj : jet DiscD f g h l) :
    ∃ dd : Fin 2 → Fin 2 → DiscScalar,
      (∀ i k, DiscD False k (![g, h] i) (dd i k)) ∧ l = dd 0 0 + dd 1 1 := by
  obtain ⟨_, _, x, y, z, w, hx, hy, hz, hw, hl⟩ := hj
  refine ⟨![![x, y], ![z, w]], ?_, hl⟩
  intro i k
  fin_cases i <;> fin_cases k
  · exact hx
  · exact hy
  · exact hz
  · exact hw

theorem div_ae {a : ℝ} {g h v : DiscScalar}
    (hd : g + h + (I * a) • v = 0) :
    ∀ᵐ x ∂discMeasure, g x + h x + I * a * v x = 0 := by
  have hz := Lp.coeFn_add (g + h) ((I * a) • v)
  rw [hd] at hz
  filter_upwards [hz, Lp.coeFn_add g h, Lp.coeFn_smul (I * a) v,
    Lp.coeFn_zero ℂ 2 discMeasure] with x h₀ h₁ h₂ h₃
  simp only [Pi.add_apply, h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h₀
  exact h₀.symm

theorem momentum_ae {R a : ℝ} (hR : 0 < R) (z : ℂ) (u : Vel)
    (j : Fin 3) (d e p : DiscScalar)
    (he : force R a u j + z • u j = ((1 : ℂ) + (a : ℂ) ^ 2) • u j - (d + e) + p) :
    ∀ᵐ x ∂discMeasure, ((1 - z) / (R : ℂ) + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)) * u j x -
      (if j = 2 then 2 * ((x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x) else 0) +
      (R : ℂ)⁻¹ * p x = (d x + e x - (a : ℂ)^2 * u j x) / R := by
  let k : ℂ := 1 + (a : ℂ)^2
  have eq := Lp.coeFn_add (force R a u j) (z • u j)
  rw [he] at eq
  have hr : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  filter_upwards [eq, force_ae R a u j, Lp.coeFn_smul z (u j),
    Lp.coeFn_add (k • u j - (d + e)) p, Lp.coeFn_sub (k • u j) (d + e),
    Lp.coeFn_smul k (u j), Lp.coeFn_add d e] with x h h₀ h₁ h₂ h₃ h₄ h₅
  dsimp only [k] at h₂ h₃ h₄
  simp only [h₂, h₃, h₄, h₅, h₁, h₀, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at h
  by_cases hj : j = 2
  · rw [if_pos hj] at h ⊢
    field_simp
    linear_combination h
  · rw [if_neg hj] at h ⊢
    field_simp
    linear_combination h

theorem pressure_ae (R a : ℝ) (p q r : DiscScalar) :
    ∀ᵐ x ∂discMeasure, ∀ j : Fin 3,
      ![((R : ℂ)⁻¹ • q) x, ((R : ℂ)⁻¹ • r) x, I * a * ((R : ℂ)⁻¹ • p) x] j =
        (R : ℂ)⁻¹ * (![q, r, (I * a) • p] j) x := by
  filter_upwards [Lp.coeFn_smul (R : ℂ)⁻¹ p, Lp.coeFn_smul (R : ℂ)⁻¹ q,
    Lp.coeFn_smul (R : ℂ)⁻¹ r, Lp.coeFn_smul (I * a) p] with x h₀ h₁ h₂ h₃
  intro j
  fin_cases j
  · exact h₁
  · exact h₂
  · change I * a * ((R : ℂ)⁻¹ • p) x = (R : ℂ)⁻¹ * ((I * a) • p) x
    rw [h₀, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem eigen_of_stokes {R a : ℝ} {n : ℤ} {z : ℂ} {u : Vel} {p : DiscScalar}
    (hR : 0 < R) (hu : u ∈ sector n) (hne : u ≠ 0)
    (hp : ∀ t, pull t p = chi n t • p)
    (hs : stokes DiscD (test (fun _ => 1)) 1 a (force R a u + z • u) u p) :
    Eigen R a n ((1 - z) / (R : ℂ)) := by
  obtain ⟨g, h, l, q, r, H, hq, hr, _, hd, e₀, e₁, e₂⟩ := hs
  choose dd hdd hl using fun i => unpack_jet (H i)
  have hdp : ∀ t, pull t ((R : ℂ)⁻¹ • p) = chi n t • ((R : ℂ)⁻¹ • p) := by
    intro t
    rw [map_smul, hp, smul_comm]
  refine ⟨u.ofLp, (R : ℂ)⁻¹ • p, ![g, h], fun i k j => dd j i k,
    ![(R : ℂ)⁻¹ • q, (R : ℂ)⁻¹ • r], fun h => hne (WithLp.ofLp_injective 2 h),
    mode_of_sector hu hdp, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i
    · exact (H j).1
    · exact (H j).2.1
  · intro i k j
    fin_cases i
    · exact hdd j 0 k
    · exact hdd j 1 k
  · intro i
    fin_cases i
    · exact weak_smul hq _
    · exact weak_smul hr _
  · have hm (j : Fin 3) : force R a u j + z • u j =
        ((1 : ℂ) + (a : ℂ)^2) • u j - (dd j 0 0 + dd j 1 1) + ![q, r, (I * a) • p] j := by
      rw [← hl, ← ofReal_one]
      fin_cases j
      · exact e₀
      · exact e₁
      · exact e₂
    have hw := ae_all_iff.mpr fun j => momentum_ae hR z u j _ _ _ (hm j)
    filter_upwards [hw, div_ae hd, pressure_ae R a p q r] with x hx hy hz
    refine ⟨hy, fun j => ?_⟩
    exact (congrArg (_ + ·) (hz j)).trans (hx j)

end Pipeflow.Modal
