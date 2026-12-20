/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyCoercive

/-! # The compact inverse of the shifted symmetric pencil -/

noncomputable section
namespace Pipeflow.EnergyProof
open Graph Modal Complex
open scoped InnerProductSpace Ring

variable {n : ℤ}

lemma recover {a t : ℝ} {x : domain n} {f : sector n}
    (ht : t < shift)
    (hf : readVel n x = (((shift - t)⁻¹:ℝ):ℂ) • f)
    (he : drive (toVel (vel x)) + (81:ℂ) • (f : Vel) =
      (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x)) :
    (81:ℂ) • shearOp (toVel (vel x)) = (↑(81*t+a^2 : ℝ):ℂ) • toVel (vel x) -
      toVel (lap x) + toVel (press a x) := by
  have eq : (f : Vel) = (↑(shift-t) : ℂ) • toVel (vel x) := by
    have hu : toVel (vel x) = (((shift-t)⁻¹:ℝ):ℂ) • (f:Vel) :=
      congrArg Subtype.val hf
    rw [hu,ofReal_inv,smul_inv_smul₀ (ofReal_ne_zero.mpr (sub_pos.mpr ht).ne')]
  rw [eq] at he
  change (81:ℂ) • shearOp (toVel (vel x)) - (↑(81*shift):ℂ) • toVel (vel x) +
    (81:ℂ) • (↑(shift-t):ℂ) • toVel (vel x) = _ at he
  rw [← eq_sub_iff_add_eq,sub_eq_iff_eq_add] at he
  rw [he]
  push_cast
  module

private lemma pencil_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {B : ℝ → E →L[ℂ] E} (hB : Continuous B)
    (h : ∀ a, IsUnit (1 - B a)) : Continuous fun a => (1 - B a)⁻¹ʳ := by
  let A (a : ℝ) := 1 - B a
  have ha : Continuous A := continuous_const.sub hB
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hp : IsUnit (A a) := h a
  have hi : ContinuousAt (fun q => (A q)⁻¹ʳ) a :=
    (differentiableAt_inverse (𝕜 := ℂ) hp).continuousAt.comp (x := a) ha.continuousAt
  exact hi

variable (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
  ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
include ibp

theorem solver (hn : n ≠ 0) (hl : IsCompactOperator (low n))
    (hb : ∀ y : target n, ∃! x : domain n, principal n x = y) :
    ∃ X : ℝ → sector n →L[ℂ] domain n, Continuous X ∧
      (∀ a, ((readVel n).comp (X a)).IsPositive) ∧
      ∀ a (x : domain n) (f : sector n), X a f = x ↔
        drive (toVel (vel x)) + (81:ℂ) • (f : Vel) =
          (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) ∧
        du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 := by
  obtain ⟨S,hS⟩ := inverse_on (principal n) (target n) hb
  let A (a : ℝ) := 1 - lift S (lower n a) (lower_mem a)
  have hi (a) : IsUnit (A a) := invertible ibp hn hl S hS a
  let X (a : ℝ) := (A a)⁻¹ʳ.comp (S.comp (source n))
  have hx : Continuous X := by
    have hc : Continuous fun a => (A a)⁻¹ʳ := pencil_cont (lower_cont S) hi
    exact hc.clm_comp continuous_const
  have he (a : ℝ) (x : domain n) (f : sector n) : X a f = x ↔ A a x = S (source n f) := by
    constructor
    · rintro rfl
      exact congrArg (fun B : domain n →L[ℂ] domain n => B (S (source n f)))
        (Ring.mul_inverse_cancel (A a) (hi a))
    · intro h
      change (A a)⁻¹ʳ (S (source n f)) = x
      rw [← h]
      exact congrArg (fun B : domain n →L[ℂ] domain n => B x)
        (Ring.inverse_mul_cancel (A a) (hi a))
  refine ⟨X,hx,?_,fun a x f => (he a x f).trans (solve_iff S hS a x f)⟩
  intro a
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro f
  let x := X a f
  obtain ⟨hm,hd⟩ := (solve_iff S hS a x f).mp ((he a x f).mp rfl)
  obtain ⟨hpos,him⟩ := shift_coercive hm (lap_pair_nonpos ibp x) (lap_real ibp x)
    (press_pair ibp x hd)
  refine ⟨?_,(sq_nonneg _).trans hpos⟩
  exact Complex.ext rfl him.symm

end Pipeflow.EnergyProof
