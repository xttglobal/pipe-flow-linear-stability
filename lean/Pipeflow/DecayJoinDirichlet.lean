/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinRotation

/-! # Dirichlet estimates in the three scalar angular sectors -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal

private lemma tangential_le (g h : DiscScalar) :
    ‖coord 0 g - coord 1 h‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  let v := coord 0 g - coord 1 h
  have hs : ‖v‖ ^ 2 = (inner ℂ v (coord 0 g - coord 1 h)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  rw [inner_sub_right, coord_symm, coord_symm] at hs
  have hb := (re_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add (norm_inner_le_norm (𝕜 := ℂ) (coord 0 v) g)
      (norm_inner_le_norm (𝕜 := ℂ) (coord 1 v) h)))
  change ‖v‖ ^ 2 ≤ _
  linarith only [hb, hs, coord_sq v, sq_nonneg (‖coord 0 v‖ - ‖g‖),
    sq_nonneg (‖coord 1 v‖ - ‖h‖)]

lemma angular_sq {n : ℤ} {f : DiscScalar} {d : Fin 2 → DiscScalar}
    (h : f ∈ Graph.angular n) (hd : ∀ i, DiscD True i f (d i)) :
    (n : ℝ)^2 * ‖f‖^2 ≤ ‖d 0‖^2 + ‖d 1‖^2 := by
  have he := tangential_le (d 1) (d 0)
  rw [angular_deriv h hd, norm_smul, norm_mul, norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs, add_comm] at he
  exact he

lemma combine {n : ℤ} {u : DiscVector} {p : DiscScalar} {d : Fin 2 → DiscVector}
    {c : ℝ} (ht : ModeType n u p) (hd : ∀ i j, DiscD True i (u j) (d i j))
    (hs : ∀ k, k = n + 1 ∨ k = n - 1 ∨ k = n → ∀ (f : DiscScalar) (g : Fin 2 → DiscScalar),
      f ∈ Graph.angular k → (∀ i, DiscD True i f (g i)) →
      c * ‖f‖^2 ≤ ‖g 0‖^2 + ‖g 1‖^2) :
    c * discSize u ^ 2 ≤ discSize (d 0) ^ 2 + discSize (d 1) ^ 2 := by
  obtain ⟨hp,hm,hv,_⟩ := Graph.mode_iff.mp ht
  have A := hs _ (.inl rfl) _ (fun i => d i 0 + I • d i 1) hp
    (fun i => weak_add (hd i 0) (weak_smul (hd i 1) I))
  have B := hs _ (.inr (.inl rfl)) _ (fun i => d i 0 - I • d i 1) hm
    (fun i => weak_sub (hd i 0) (weak_smul (hd i 1) I))
  have C := hs _ (.inr (.inr rfl)) _ (fun i => d i 2) hv (fun i => hd i 2)
  have e (v : DiscVector) : ‖v 0 + I • v 1‖^2 + ‖v 0 - I • v 1‖^2 =
      2 * (‖v 0‖^2 + ‖v 1‖^2) := by
    simpa only [norm_smul, norm_I, one_mul] using parallelogram_law_with_norm ℂ (v 0) (I • v 1)
  rw [size_sq, size_sq, size_sq]
  linarith only [A, B, C, e (d 0), e (d 1), congrArg (c * ·) (e u)]

lemma high_order {n : ℤ} {u : DiscVector} {p : DiscScalar} {d : Fin 2 → DiscVector}
    (ht : ModeType n u p) (hd : ∀ i j, DiscD True i (u j) (d i j)) (a : ℝ) :
    (dissipation a n - 578/100) * discSize u ^ 2 ≤
      discSize (d 0) ^ 2 + discSize (d 1) ^ 2 + a^2 * discSize u ^ 2 := by
  rw [dissipation, Nat.cast_natAbs, Int.cast_abs, add_sub_assoc, add_comm (a^2), add_mul]
  refine add_le_add_left (combine ht hd ?_) _
  intro k hk f g hf hg
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (angular_sq hf hg)
  apply sub_le_iff_le_add.mpr
  refine max_le (le_add_of_nonneg_left (sq_nonneg _)) ?_
  rcases hk with hk | hk | hk <;> rw [hk] <;> push_cast <;>
    linarith only [sq_abs (n:ℝ), neg_le_abs (n:ℝ), le_abs_self (n:ℝ), abs_nonneg (n:ℝ)]

end Pipeflow.DecayWork
