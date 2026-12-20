/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphEquations

/-! # Identifying the operator equation pointwise -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Filter Complex
variable {n : ℤ}

lemma scalar_iff (f g : DiscScalar) : f = g ↔ ∀ᵐ x ∂discMeasure, f x = g x :=
  ⟨by rintro rfl; exact EventuallyEq.rfl, Lp.ext⟩

lemma div_iff (a : ℝ) (y : Jet) :
    du y 0 0 + du y 1 1 = (-(I * a)) • vel y 2 ↔
    ∀ᵐ x ∂discMeasure, du y 0 0 x + du y 1 1 x + I * a * vel y 2 x = 0 := by
  rw [scalar_iff]
  apply eventually_congr
  filter_upwards [Lp.coeFn_add (du y 0 0) (du y 1 1),
    Lp.coeFn_smul (-(I * a)) (vel y 2)] with x h₁ h₂
  simp only [h₁, h₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, eq_neg_iff_add_eq_zero]

lemma grad_ae (R a : ℝ) (y : Jet) (j : Fin 3) :
    ∀ᵐ x ∂discMeasure, planar ((R : ℂ) • dp y) j x - (-(I * a) • axial ((R : ℂ) • prs y) j) x =
      R * ![dp y 0 x, dp y 1 x, I * a * prs y x] j := by
  have hz : ⇑((-(I * a)) • (0 : DiscScalar)) =ᵐ[discMeasure] fun _ => (0 : ℂ) := by
    rw [smul_zero]
    exact Lp.coeFn_zero ℂ 2 discMeasure
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 discMeasure, Lp.coeFn_smul (R : ℂ) (dp y 0),
    Lp.coeFn_smul (R : ℂ) (dp y 1), Lp.coeFn_smul (R : ℂ) (prs y),
    Lp.coeFn_smul (-(I * a)) ((R : ℂ) • prs y)] with x h h0 hx hy hp hk
  simp only [Pi.smul_apply, smul_eq_mul] at hx hy hp hk
  fin_cases j
  · exact (congrArg₂ (· - ·) hx h).trans (sub_zero _)
  · exact (congrArg₂ (· - ·) hy h).trans (sub_zero _)
  · change (0 : DiscScalar) x - ((-(I * a)) • (R : ℂ) • prs y) x = R * (I * a * prs y x)
    rw [h0, Pi.zero_apply, hk, hp]
    ring

lemma balance (R a : ℝ) (hR : 0 < R) (s u v w G d e l k : ℂ) (b : Prop) [Decidable b]
    (h : l - k = R * G) :
    l - (d + e) = (-(R : ℂ) * I * a) * (v * u) + (if b then 2 * R * w else 0) +
      (-(a : ℂ)^2) * u + k + s * (-R * u) ↔
    (s + I * a * v) * u - (if b then 2 * w else 0) + G =
      (d + e - (a : ℂ)^2 * u) / R := by
  rw [eq_div_iff (ofReal_ne_zero.mpr hR.ne')]
  split_ifs <;> constructor <;> intro he
  · linear_combination he - h
  · linear_combination he + h
  · linear_combination he - h
  · linear_combination he + h

lemma momentum_iff (R a : ℝ) (hR : 0 < R) (s : ℂ) (y : domain n) :
    momentum R a s (scale R y) ↔ ∀ᵐ x ∂discMeasure,
      ∀ j : Fin 3, (s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)) * vel y j x -
        (if j = 2 then 2 * ((x 0 : ℂ) * vel y 0 x + (x 1 : ℂ) * vel y 1 x) else 0) +
        ![dp y 0 x, dp y 1 x, I * a * prs y x] j =
        (ddu y 0 0 j x + ddu y 1 1 j x - (a : ℂ)^2 * vel y j x) / R := by
  unfold momentum
  rw [funext_iff, eventually_all]
  refine forall_congr' fun j => ?_
  let u := vel y j
  let F := forcing R a (vel y) j
  let A := (-(a : ℂ)^2) • u
  let B := (-(I * a)) • axial ((R : ℂ) • prs y) j
  let S := s • (-(R : ℂ)) • u
  let G := planar ((R : ℂ) • dp y) j
  let d := ddu y 0 0 j
  let e := ddu y 1 1 j
  change G - (d + e) = F + A + B + S ↔ _
  rw [scalar_iff]
  apply eventually_congr
  filter_upwards [Lp.coeFn_sub G (d + e), Lp.coeFn_add d e,
    Lp.coeFn_add (F + A + B) S, Lp.coeFn_add (F + A) B, Lp.coeFn_add F A,
    Lp.coeFn_smul (-(a : ℂ)^2) u, Lp.coeFn_smul s ((-(R : ℂ)) • u), Lp.coeFn_smul (-(R : ℂ)) u,
    forcing_ae R a (vel y) j, grad_ae R a y j] with x hl hd hr hb ha hv hs ht hf hg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl hd hr hb ha hv hs ht
  change F x = _ at hf
  change A x = _ at hv
  change S x = _ at hs
  rw [hl,hd,hr,hb,ha,hv,hs,ht,hf]
  exact balance R a hR s (u x) _ _ _ _ _ _ _ (j = 2) hg

lemma scaled_equations (R a : ℝ) (hR : 0 < R) (s : ℂ) (y : domain n) :
    principal n (scale R y) = (constantTerm n R a + s • linearTerm R) (low n (scale R y)) ↔
      equations R a s y := by
  rw [principal_iff, momentum_iff R a hR, div_iff, and_comm, ← eventually_and]
  rfl

end Pipeflow.Graph

