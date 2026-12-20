/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModeLimitData
import Pipeflow.DecayJoinModes

/-! # The inhomogeneous equation on the Stokes graph -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Complex
variable {n : ℤ} {R a : ℝ} {z : ℂ} {u f : DiscVector}

private lemma forced_balance (hR : 0 < R) (a : ℝ) (s u v w G d e l k f : ℂ)
    (b : Prop) [Decidable b] (h : l - k = R * G)
    (he : (s + I * a * v) * u - (if b then 2 * w else 0) + G =
      (d + e - (a : ℂ)^2 * u) / R + f) :
    l - (d + e) = (-(R : ℂ) * I * a) * (v * u) + (if b then 2 * R * w else 0) +
      (-(a : ℂ)^2) * u + k + s * (-R * u) + R * f := by
  have he' := (balance R a hR s u v w (G - f) d e (l - R * f) k b
    (by rw [mul_sub, ← h]; abel)).mpr (by rw [← add_sub_assoc, he, add_sub_cancel_right])
  rw [sub_right_comm] at he'
  exact sub_eq_iff_eq_add.mp he'

private lemma forced_momentum (hR : 0 < R) (y : domain n)
    (he : ∀ᵐ x ∂discMeasure, ∀ j : Fin 3,
      (z + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)) * vel y j x -
        (if j = 2 then 2 * ((x 0 : ℂ) * vel y 0 x + (x 1 : ℂ) * vel y 1 x) else 0) +
        ![dp y 0 x, dp y 1 x, I * a * prs y x] j =
        (ddu y 0 0 j x + ddu y 1 1 j x - (a : ℂ)^2 * vel y j x) / R + f j x) :
    planar ((R : ℂ) • dp y) - (ddu y 0 0 + ddu y 1 1) =
      forcing R a (vel y) + (-(a : ℂ)^2) • vel y + (-(I * a)) • axial ((R : ℂ) • prs y) +
        z • (-(R : ℂ)) • vel y + (R : ℂ) • f := by
  funext j
  let v := vel y j
  let F := forcing R a (vel y) j
  let A := (-(a : ℂ)^2) • v
  let B := (-(I * a)) • axial ((R : ℂ) • prs y) j
  let S := z • (-(R : ℂ)) • v
  let G := planar ((R : ℂ) • dp y) j
  let d := ddu y 0 0 j
  let e := ddu y 1 1 j
  change G - (d + e) = F + A + B + S + (R : ℂ) • f j
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_sub G (d + e), Lp.coeFn_add d e,
    Lp.coeFn_add (F + A + B + S) ((R : ℂ) • f j), Lp.coeFn_smul (R : ℂ) (f j),
    Lp.coeFn_add (F + A + B) S, Lp.coeFn_add (F + A) B, Lp.coeFn_add F A,
    Lp.coeFn_smul (-(a : ℂ)^2) v, Lp.coeFn_smul z ((-(R : ℂ)) • v), Lp.coeFn_smul (-(R : ℂ)) v,
    forcing_ae R a (vel y) j, grad_ae R a y j] with x hx hl hd hr hq hs hb ha hv ht hu hf hg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl hd hr hq hs hb ha hv ht hu
  change F x = _ at hf
  change A x = _ at hv
  change S x = _ at ht
  rw [hl,hd,hr,hq,hs,hb,ha,hv,ht,hu,hf]
  exact forced_balance hR a z (v x) _ _ _ _ _ _ _ _ (j = 2) hg (hx j)

/-- Scaling the pressure by R multiplies the forcing by R. The divergence
and its two first derivatives have no residual. -/
lemma forced_jet (hR : 0 < R) (h : ForcedMode R a n z u f) :
    ∃ x : domain n, vel x = u ∧ principal n x =
      (constantTerm n R a + z • linearTerm R) (low n x) + ((R : ℂ) • f, 0) := by
  obtain ⟨p,d,dd,g,hm,hd,hdd,hg,he⟩ := h
  let y : domain n := ⟨(u,p,d,dd,g),hm,hd,hdd,hg⟩
  let x := scale R y
  refine ⟨x,rfl,?_⟩
  let b : target n := ⟨(constantTerm n R a + z • linearTerm R) (low n x),
    (target n).add_mem (constant_mem R a x) ((target n).smul_mem z (linear_mem R x))⟩
  have hdiv : du x 0 0 + du x 1 1 + correction n (prs x) = b.val.2.1 := by
    have h₁ := (div_iff a x).mpr (he.mono fun _ hx => hx.1)
    change _ = (0 : DiscScalar) + (-(a : ℂ)^2) • 0 + (-(I * a)) • vel x 2 +
      correction n (prs x) + z • (-(R : ℂ)) • 0
    rw [h₁]
    simp
  change principal n x = (b.val.1, b.val.2) + ((R : ℂ) • f, 0)
  rw [Prod.mk_add_mk, add_zero]
  refine Prod.ext ?_ (Prod.ext hdiv (funext (divergence_gradient x b hdiv)))
  change _ = forcing R a (vel y) + (-(a : ℂ)^2) • vel y + (-(I * a)) • axial ((R : ℂ) • prs y)
    + 0 + z • (-(R : ℂ)) • vel y + (R : ℂ) • f
  rw [add_zero]
  exact forced_momentum hR y (he.mono fun _ hx => hx.2)

private lemma sub_lift (S : target n →L[ℂ] domain n) (p c l : target n)
    (x : domain n) (hx : S p = x) (z : ℂ) :
    x - (S c + z • S l) = S (p - (c + z • l)) := by
  rw [map_sub S, map_add S, map_smul S, hx]

/-- The lifted equation has a right hand side in the domain of the
principal inverse even though no mode condition on f was imposed. -/
lemma forced_lift (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (hR : 0 < R) (h : ForcedMode R a n z u f) :
    ∃ (x : domain n) (b : target n), vel x = u ∧ b.val = ((R : ℂ) • f, 0) ∧
      (1 - (lift S (constantTerm n R a) (constant_mem R a) + z •
        lift S (linearTerm R) (linear_mem R))) x = S b := by
  obtain ⟨x,hx,he⟩ := forced_jet hR h
  let c : target n := ⟨constantTerm n R a (low n x), constant_mem R a x⟩
  let l : target n := ⟨linearTerm R (low n x), linear_mem R x⟩
  let p : target n := ⟨principal n x, principal_mem x⟩
  refine ⟨x, p - (c + z • l), hx, sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _)), ?_⟩
  exact sub_lift S p c l x ((hS p x).mpr rfl) z

end Pipeflow.Graph
